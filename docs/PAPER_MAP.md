# Paper → Lean map

Each claim of the Faunus paper (`Faunus.pdf`) and where it is formalized. Status: ✅ proved,
🟡 stated / partially proved, ⬜ planned (week in parentheses).

## §3.1 Structure and KV-block layout

| Claim | Lean | Status |
|---|---|---|
| KV-block = 12-bit fp · 50-bit ptr · free bit · lock bit, 8 B | `Faunus.KVBlock`, `KVBlock.encode` / `decode` | ✅ |
| Layout is a bijection on 64-bit words | `KVBlock.decode_encode`, `KVBlock.encode_decode` | ✅ |
| Leaf = header + exactly `C` unsorted blocks, free blocks may be interleaved | `Faunus.Leaf` | ✅ |
| Fence keys give each node its key range | `Faunus.Fences.Covers` | ✅ (definition) |
| B-link tree: per-level linked lists, internal nodes, CS cache | — | ⬜ (W3) |

## §3.2 Operations

| Claim | Lean | Status |
|---|---|---|
| Fingerprint hits = occupied blocks with matching fp | `Leaf.fpHits`, `Leaf.mem_fpHits` | ✅ |
| Insert captures the *first* free block; none means the leaf is full | `Leaf.firstFree?_eq_some_iff`, `Leaf.firstFree?_eq_none_iff` | ✅ |
| Insert adds one to occupancy, delete removes one | `Leaf.occupancy_setBlock_occupy`, `Leaf.occupancy_setBlock_free` | ✅ |
| Read / insert / delete / update protocols as client programs | — | ⬜ (W2) |
| Sequential meaning of the four operations | `Faunus.Spec.Op.step` | ✅ |

## §3.3 SMOs

| Claim | Lean | Status |
|---|---|---|
| FAA(+1) on an unlocked block sets only the lock bit (no carry) | `KVBlock.faa_inc_eq_setLock`, `WordMem.faa_lock_decode` | ✅ |
| FAA(−1) unlocks symmetrically | `KVBlock.faa_dec_eq_clearLock`, `WordMem.faa_unlock_decode`, `WordMem.faa_inc_faa_dec` | ✅ |
| Without the node lock, a double FAA(+1) would corrupt a block | `KVBlock.faa_inc_locked_flips_free`, `KVBlock.faa_double_inc_corrupts` | ✅ |
| IDU's CAS fails on a locked block ("verified via the modifying CAS") | `WordMem.idu_cas_fails_on_locked`, `KVBlock.locked_ne_unlocked` | ✅ |
| Watermarks are consistent | `Leaf.not_needsSplit_and_needsRelease` | ✅ |
| Split / merge preserve the tree and the abstract map | — | ⬜ (W3) |

## §4 Concurrency control

| Claim | Lean | Status |
|---|---|---|
| §4.1 IDU–IDU: of two racing CASes on the same read value, the loser fails | `WordMem.cas_race_loser_fails` | ✅ (single-word core) |
| §4.1 corner case: stale insert after split + delete (random refill) | — | ⬜ (W4) |
| §4.2 SMO–IDU, all three scenarios of Fig. 7 | — | ⬜ (W4) |
| §4.3 Read–IDU, memory reuse + checksum | — | ⬜ (W2/W4) |
| §4.4 Deadlock freedom | — | ⬜ (W5) |
| §4.5 Parallel duplicate inserts resolved by re-read | — | ⬜ (W2/W4) |
| Linearizability for any number of clients | — | ⬜ (W4) |

## Errata and deviations found so far

1. **§3.2, delete step iii** says delete "changes the free bit to 0". Under Fig. 3 (1 = free)
   and the insert procedure (free bit 1 → 0), that would mark the block *occupied*. We model
   delete as setting the free bit to 1 (`KVBlock.freed`).
2. **Bit order.** Fig. 3 lists the fields but not their order in the word. §3.3 requires the
   lock bit to be the least-significant bit (FAA(+1) must only flip it), so we fix the
   layout fp[63:52] · ptr[51:2] · free[1] · lock[0].
