# Faunus formalization: 5-week plan

Goal: a Lean 4 + Mathlib model of Faunus (the paper in `Faunus.pdf`), and machine-checked proofs that the KV-store stays **correct and coherent when many clients and SMO entities act on it concurrently**, including when clients crash mid-operation.

Section references (§) are to the paper. `docs/PAPER_MAP.md` tracks which claims are proved.

## Target theorems

1. **Safety invariant.** Every reachable state, with any number of clients and SMO entities and any interleaving, satisfies `Faunus.Sys.Inv`:
   - every occupied KV-block points to an immutable KV-item, carries its key's fingerprint, and sits in a live leaf whose fences cover the key;
   - live leaves have pairwise disjoint key ranges that together cover the whole key space;
   - no item pointer appears in two blocks;
   - **every lock in memory (node lock or block lock bit) is held by a trusted SMO entity, never by a client.** This is the "IDU lock-free" property: a crashed client cannot hold anything others need;
   - `FAA(+1)` only ever hits unlocked blocks and `FAA(−1)` only locked ones, so no carry corrupts a block (§3.3).
2. **Linearizability.** Every execution is linearizable with respect to the sequential KV-store spec, under the assumption that **no two inserts of the same key overlap in time**. Reads, updates and deletes of the same key, inserts of different keys, and SMOs may all overlap freely. Clients may crash: a crashed operation simply stays pending.
3. **Progress.**
   - SMO entities never wait: once an SMO has its locks, it finishes in a bounded number of its own steps, and lock acquisition never blocks (§4.4).
   - Read, update and delete are obstruction-free: from any reachable state with no SMO in progress, a client running alone completes its operation.
4. **Probability.** A uniformly random 62-bit refill collides with any one of `n` stale values with probability `n / 2^62`. This justifies the freshness assumption below (§4.2).

## Agreed decisions

- **Delete's free bit.** The text of §3.2 says "free bit to 0". We follow Fig. 3 (1 = free); the text is a typo (confirmed).
- **Delete removes every copy.** The user confirmed that delete sees every copy of the key in the leaf. In the model a key has at most one copy whenever linearizability is claimed, so delete frees the one copy it finds.
- **Inserts of the same key.** Two overlapping `insert(k, ·)` can both succeed (§4.5), so strict insert-if-absent semantics cannot hold for them. Theorem 2 assumes they do not overlap. The relaxed spec, in which an insert on a present key may cancel, be a no-op, or overwrite, is conjectured to hold in general. Proving it needs prophecy variables (linearization points that depend on the future) and is left open.

## Modeling decisions

| Paper concept | Model |
|---|---|
| KV-block (Fig. 3) | Week 1: exact 64-bit layout, with FAA lemmas on `BitVec 64`. System level: `Faunus.Sys.Blk` with free bit, lock bit, fingerprint and an unbounded pointer/tag field. |
| Random refill (§4.1–4.2) | **Freshness oracle:** every pointer and refill tag comes from a global counter and is never reused, so there is no ABA. Week 5 bounds the real-world collision probability. |
| RDMA verbs | One atomic step per verb. A client's leaf read is an atomic snapshot (the paper assumes this in §4.3: "a reader always reads a coherent and valid leaf node"). |
| KV-items | Immutable once written, never reused. The paper detects reuse by checksum and retries (§4.3); a retry is a stutter. |
| Internal nodes, client cache, B-link routing | Not modeled. A client may read **any** leaf and must check it is live and that its fences cover the key. This over-approximates every routing strategy, so safety and linearizability hold for any index layer. |
| SMO entities (§3.3, Fig. 5) | Trusted threads. They acquire node locks all-or-nothing (contenders cancel, §4.4), FAA-lock each block in separate steps, restructure in one step, then FAA-unlock each block and release. Restructuring is specified relationally (`Faunus.Sys.Restructure`); a concrete split is shown to satisfy it. |
| Crashes | A crashed thread takes no further steps. All theorems quantify over every execution, so they hold for executions in which any client stops at any point. |
| In-order delivery | Assumed (RDMA RC). OOO-RDMA (§6) is not modeled. |

## Week-by-week

| Week | Branch | Content |
|---|---|---|
| 1 | `formalization` | Lake + Mathlib, CI, axiom audit. 64-bit KV-block layout and FAA lemmas, RDMA word verbs, leaf snapshots, sequential spec. |
| 2 | `week2-framework-model` | Generic linearizability framework (`Faunus.Framework`). The full system model: state, client and SMO program counters, the step relation for every client and SMO action, executions. |
| 3 | `week3-safety` | The safety invariant `Inv` and its preservation by every step, including SMOs. Lock discipline. The frozen-leaf lemma that justifies atomic restructuring. A concrete split satisfies `Restructure`. |
| 4 | `week4-linearizability` | Abstraction function, the no-duplicate invariant under the no-overlapping-inserts assumption, and the linearizability theorem. |
| 5 | `week5-progress` | SMO wait-freedom, client obstruction-freedom, the refill-collision probability bound, the headline theorem list, and docs. |

Each week is developed on its branch and merged into `dev`.

## Status

All five weeks are done. `lake build` passes with no warnings, and the axiom audit passes.
Deviations from the targets above:

- Linearizability's assumption is weaker than stated in target 2. Only *pre-linearization*
  overlaps of same-key inserts are excluded (`Faunus.Sys.NCI`).
- Progress: SMO wait-freedom is stated as "always enabled + strictly decreasing rank".
  Client obstruction-freedom covers read (even with SMOs active), delete, update, and insert
  into a leaf with room, when no SMO is active.
- Probability: exact single-refill collision probability. The union bound over many refills
  is noted, not formalized.

## Out of scope (documented, not proved)

- Torn (non-atomic) leaf reads, and torn SMO writes seen by readers.
- Linearizability with overlapping inserts of the same key (relaxed spec, needs prophecy).
- The internal-node index and its own SMOs (parent updates). Routing is abstracted as above.
- OOO-RDMA (§6) and the performance claims (§5).
