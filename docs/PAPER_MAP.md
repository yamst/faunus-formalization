# Paper → Lean map

Each claim of the Faunus paper (`Faunus.pdf`) and where it is formalized. Status:
✅ proved, 🟡 proved under a stated assumption or for an abstraction, ➖ out of scope.
`Faunus/Main.lean` restates the headline results.

## §3.1 Structure and KV-block layout

| Claim | Lean | Status |
|---|---|---|
| KV-block = 12-bit fp · 50-bit ptr · free bit · lock bit, 8 B | `Faunus.KVBlock`, `KVBlock.encode` / `decode` | ✅ |
| Layout is a bijection on 64-bit words | `KVBlock.decode_encode`, `KVBlock.encode_decode` | ✅ |
| Leaf = header + exactly `C` unsorted blocks, free blocks may be interleaved | `Faunus.Leaf`, `Faunus.Sys.LeafSt` | ✅ |
| Fence keys give each node its key range | `Faunus.Fences.Covers` | ✅ (definition) |
| Live leaves' ranges are disjoint and cover the key space | `Faunus.Sys.MemInv.disjoint`, `MemInv.cover` | ✅ |
| B-link tree: internal nodes, sibling links, client cache | Abstracted: clients may read **any** leaf and validate it (`Faunus.Sys.Target`) | 🟡 |

## §3.2 Operations

| Claim | Lean | Status |
|---|---|---|
| Fingerprint hits = occupied blocks with matching fp | `Leaf.fpHits`, `Leaf.mem_fpHits`, `Faunus.Sys.IsHit` | ✅ |
| Insert captures the *first* free block; none means the leaf is full | `Leaf.firstFree?_eq_some_iff`, `Faunus.Sys.firstFree` | ✅ |
| Read / insert / delete / update protocols as client programs | `Faunus.Sys.Step` (constructors `read` … `updCasFail`) | ✅ (model) |
| Sequential meaning of the four operations | `Faunus.Spec.Op.step` | ✅ |
| Delete frees the block with a random refill | `Step.delCasOk` (fresh tag) | ✅ (model) |

## §3.3 SMOs

| Claim | Lean | Status |
|---|---|---|
| FAA(+1) on an unlocked block sets only the lock bit (no carry) | `KVBlock.faa_inc_eq_setLock`, `WordMem.faa_lock_decode`, `Sys.Blk.faaInc_of_unlocked` | ✅ |
| FAA(−1) unlocks symmetrically | `KVBlock.faa_dec_eq_clearLock`, `Sys.Blk.faaDec_of_locked` | ✅ |
| Without the node lock, a double FAA(+1) would corrupt a block | `KVBlock.faa_inc_locked_flips_free`, `KVBlock.faa_double_inc_corrupts` | ✅ |
| With the node lock, FAA(+1) only hits unlocked and FAA(−1) only locked blocks | `Faunus.Sys.Inv.step` (cases `smoLock`, `smoUnlock`), `LockInv` | ✅ |
| IDU's CAS fails on a locked block | `WordMem.idu_cas_fails_on_locked`; system: `PcInv` (`w.lock = false`) | ✅ |
| Locks are used only by SMO entities (IDU lock-freedom) | `Faunus.Main.locks_only_smo` (`LockInv.node`, `LockInv.blk`) | ✅ |
| Split preserves the tree | `Faunus.Sys.split_restructure`, `split_step` + `Inv.restructure` | ✅ |
| Any SMO (split, merge, release, combinations) preserves the tree | `Faunus.Sys.Restructure` (relational spec) + `Inv.restructure` | ✅ (merge/release covered by the spec, not built concretely) |
| SMOs preserve the abstract map | `Faunus.Sys.Restructure.copies` | ✅ |
| Watermarks are consistent | `Leaf.not_needsSplit_and_needsRelease` | ✅ |
| Internal-node SMOs (parent updates) | — | ➖ |

## §4 Concurrency control

| Claim | Lean | Status |
|---|---|---|
| §4.1 IDU–IDU: of two racing CASes on the same read value, the loser fails | `WordMem.cas_race_loser_fails`; system: `Step.*CasFail` | ✅ |
| §4.1 corner case: stale insert after split + delete is defeated by the random refill | Freshness oracle (`State.next`), `PcInv` insCas clause, `NoCopyPc.restructure` | 🟡 (freshness assumed; probability below) |
| §4.2 SMO–IDU, the three scenarios of Fig. 7 | `Faunus.Main.smo_isolation` (`locked_leaf_frozen`); every interleaving is a `Step` sequence | ✅ |
| §4.2 stale CAS fails with probability 1 − 2⁻⁶² | `Faunus.Probability.refill_collision_single`, `refill_collision` | ✅ |
| §4.3 a reader sees a coherent and valid leaf | Atomic leaf snapshot (model assumption); `readResult_eq_absMem` | 🟡 |
| §4.3 memory reuse + checksum | Items never reused (model assumption) | ➖ |
| §4.4 no deadlocks; contending entities cancel | `Faunus.Main.smo_wait_free` (`smo_enabled`, `smo_rank_lt`); all-or-nothing `smoAcquire` | ✅ |
| §4.5 parallel inserts of the same key may duplicate; re-read repairs | `Step.dedupFound` / `dedupCas` modeled; under NCI no duplicate ever exists (`LInv.nodup`) | 🟡 |
| Linearizability for any number of clients and SMOs | `Faunus.Main.linearizable` (`Faunus.Sys.linearizable`) | 🟡 (assumes no concurrent same-key inserts, `NCI`) |
| Read / update / delete never block on other clients | `solo_read`, `solo_delete`, `solo_update`, `solo_insert` | ✅ (obstruction-freedom when no SMO is active) |

## Errata and deviations found

1. **§3.2, delete step iii** says delete "changes the free bit to 0". Under Fig. 3 (1 = free)
   and the insert procedure (free bit 1 → 0), that would mark the block *occupied*. We model
   delete as setting the free bit to 1 (`KVBlock.freed`, `Sys.Blk.freed`). Confirmed typo.
2. **Bit order.** Fig. 3 lists the fields but not their order in the word. §3.3 requires the
   lock bit to be the least-significant bit (FAA(+1) must only flip it), so we fix the
   layout fp[63:52] · ptr[51:2] · free[1] · lock[0].
3. **Concurrent same-key inserts (§4.5).** Two overlapping `insert(k, ·)` on an absent key
   can both return success, so the history is not linearizable against insert-if-absent.
   §4.5's re-read repairs memory (one copy survives) but not the responses. The
   linearizability theorem therefore assumes `NCI`. A relaxed spec (insert on a present key
   may succeed and overwrite) is the natural fix; proving it needs prophecy variables.
4. **Duplicate removal and locks.** The duplicate-removing CAS of §4.5 is modeled like every
   IDU CAS: it expects an unlocked block (`Step.dedupFound` requires `lock = false`).
   Otherwise a client could free a block an SMO has locked, which breaks §3.3's FAA argument.
