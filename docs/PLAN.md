# Faunus formalization: 5-week plan

Goal: a Lean 4 + Mathlib model of Faunus (the paper in `Faunus.pdf`), and machine-checked proofs that the KV-store stays **correct and coherent when many clients (compute servers) and SMO entities act on it concurrently**, including when clients crash mid-operation.

Section references (§) are to the paper.

## What "correct and coherent" means here

The paper argues correctness informally, case by case (§4.1–§4.5). The formalization turns that into these theorems:

1. **Structural integrity (safety).** In every reachable state, the tree is a well-formed B-link tree:
   - fence keys partition the key space per level;
   - sibling links are ordered;
   - leaves hold exactly C KV-blocks;
   - every occupied KV-block sits in the leaf whose range contains its key.
2. **Coherence (refinement).** An abstraction function maps every reachable concrete state (MS memory) to an abstract map `K → Option V`. Every step of every client and SMO entity is either a stutter (no abstract change) or exactly one sequential-spec operation.
3. **Linearizability.** Every concurrent history of read/insert/delete/update by any number of clients is linearizable with respect to the sequential KV-store spec. If the protocol turns out not to satisfy the strict spec, it is linearizable with respect to the weakest spec we can justify (see the open question below).
4. **Crash tolerance.** Properties 1–3 still hold when any untrusted client stops forever at any point (§3.3, last paragraph). Clients never hold shared locks, so a stopped client cannot block or corrupt the store.
5. **Progress.**
   - Non-SMO IDU operations are lock-free: a failed CAS implies another client's successful CAS, or a running SMO.
   - SMO locking is deadlock-free (§4.4).
6. **Paper-level lemmas.**
   - FAA(±1) touches only the lock bit, and only under the node-lock precondition (§3.3).
   - The random-refill argument (§4.1, §4.2) under an explicit freshness assumption.
   - A probability bound justifying that assumption.

## Modeling decisions (fixed now, revisit only with reason)

| Paper concept | Model |
|---|---|
| KV-block (8 B, Fig. 3) | `BitVec 64` with layout fp[63:52] · ptr[51:2] · free[1] · lock[0]. Lock is the LSB, so FAA(+1) sets it (§3.3). |
| RDMA verbs | Atomic per-word steps on MS memory: READ, WRITE, CAS (returns old value), FAA. A multi-word READ (a whole leaf) is **not** atomic: it is modeled as a sequence of word reads that can interleave with other clients' steps. |
| Clients / SMO entities | Per-thread state machines with a program counter. The global system is the interleaving LTS of all threads and the memory. A crash means the thread takes no further steps. |
| SMO entities | Trusted threads (§3.3, Fig. 5). Clients submit SMO requests; only SMO entities take node locks and do FAA. |
| "Random" fingerprint/pointer on free blocks | A **freshness oracle**: every refill uses a value never used before (no ABA). Week 5 bounds the probability that real randomness violates this (≤ 2⁻⁶² per event, §4.2). |
| KV-item memory reuse + checksum (§3.4, §4.3) | Item store with generations. A checksum check passes iff the item read is the one the pointer was created for. |
| In-order delivery (RDMA RC) | Default. The OOO-RDMA variant (§6) is a stretch goal. |
| Internal-node cache (§3.1) | Stale hints: the cache can return any node ever valid. Correctness must not depend on freshness, because B-link sibling chasing and fence checks fix stale hints. |

### Open questions the formalization must settle

- **Delete's free bit.** §3.2 says delete "changes the free bit to 0", but Fig. 3 says 1 means free. We model delete as setting free := 1 and record this as a paper erratum.
- **Duplicate inserts (§4.5).** Two concurrent `insert(k, ·)` can both CAS successfully into different blocks. The left block "wins" and the right one is later deleted. If the values differ, the second insert overwrote an existing key, which a strict "insert-if-absent" spec forbids. Week 4 must decide which spec Faunus actually implements (strict, insert-as-upsert, or nondeterministic) and prove it. A counterexample to the strict spec is a valid result.
- **Which block a read returns** when two blocks hold the same key. The paper says "a KV-item with a full-key hit". For linearizability it probably has to be the leftmost one. We will check this.
- **Watermarks.** The upper and lower watermarks decide when splits and merges happen, but they don't affect correctness. They are parameters.

## Week-by-week

### Week 1: Foundations (data layout, RDMA primitives, sequential spec)
- Lake + Mathlib project, CI, module layout, conventions.
- `Faunus.Layout.KVBlock`: field encoding and decoding, round-trip theorems, and the FAA lock-bit theorems:
  - `+1` on an unlocked block only sets the lock;
  - `−1` on a locked block only clears it;
  - counterexample: a double `+1` carries into the free bit, which is why the node lock is needed.
- `Faunus.Model.RDMA`: word memory, READ/WRITE/CAS/FAA semantics and their algebraic lemmas: CAS success iff the expected value matches, frame lemmas.
- `Faunus.Layout.Leaf`: leaf node (header + C blocks), occupied/free views, fingerprint hits, first free block, occupancy, plus lemmas.
- `Faunus.Spec.KVStore`: sequential KV-store spec (abstract map, the four operations, results), sequential histories, basic lemmas.
- Done when: `lake build` is green with no `sorry`, and every definition carries its paper reference.

### Week 2: Concurrency framework and single-leaf operations
- Generic LTS framework (`Faunus.Framework`):
  - threads, interleaving, executions and traces;
  - invariants (`Invariant`, inductive-invariant rule);
  - forward simulation / refinement mapping;
  - histories with call/return events and a definition of linearizability.
- Item store with generations (KV-item WRITE/READ, checksum = generation match), and the freshness oracle.
- The client protocols of §3.2 as state machines on **one fixed leaf**, with no SMOs: read, insert (with re-read and dedup, §4.5), delete, update. Non-atomic leaf read.
- First multi-client theorems on the single leaf:
  - KV-block CAS atomicity gives IDU–IDU safety (§4.1, Fig. 6a);
  - an invariant: occupied blocks point to valid items with matching fingerprints.
- Executable small instances (`#eval` / `decide` on 2–3 clients, C = 2–4) as sanity checks.

### Week 3: B-link tree and SMOs
- Tree state in MS memory:
  - internal and leaf nodes with level (−1 = deleted), fence keys, sibling pointer, node lock;
  - an abstract tree view and the well-formedness predicate `WF`.
- Traversal: root-to-leaf search, sibling chasing on a fence miss, restart on a locked internal node, stale-cache entry points. Theorem: traversal on a `WF` tree finds the unique leaf covering `k`.
- The SMO entity protocol (§3.3):
  - take the node lock, FAA(+1) every KV-block, move blocks, refill freed blocks with fresh values;
  - write the new node and its checksum, mark deleted nodes level −1;
  - update the parent under its lock, then FAA(−1) and release locks in reverse.
  - Split, and merge/free.
- Sequential correctness of SMOs: `WF` is preserved and the abstract map is unchanged.

### Week 4: Multi-client correctness (the core result)
- The full system: N clients × M SMO entities × MS memory, with crashes.
- A global inductive invariant (the core proof). It combines:
  - `WF`;
  - item validity;
  - "a locked KV-block implies an SMO in progress on its leaf";
  - freshness of free-block contents;
  - client-local assertions per program counter (e.g. "the value I read for block i is stale ⇒ my CAS fails").
- Case lemmas mirroring the paper:
  - IDU–IDU (§4.1, including the split + delete + stale-insert corner case);
  - SMO–IDU, all three orderings of Fig. 7 (§4.2);
  - Read–IDU, memory reuse and checksum (§4.3);
  - parallel duplicate inserts (§4.5).
- Abstraction function + refinement proof, and from it **linearizability** for arbitrarily many clients. Settle the insert-spec question above.
- Crash tolerance: the invariant holds when any client is removed at any pc.

### Week 5: Progress, probability, wrap-up
- Deadlock freedom of SMO locking: locks go up the ancestor chain, contenders abort (§4.4).
- Lock-freedom of non-SMO IDU: every failed CAS is caused by a concurrent successful CAS or an SMO's FAA. Hence system-wide progress when SMOs finish (a fairness assumption on the trusted entities).
- Probability (Mathlib `PMF`): a uniformly random 62-bit refill matches a stale expected value with probability 2⁻⁶². This discharges the freshness oracle up to that bound.
- Stretch: the OOO-RDMA variant (§6). Insert needs the CAS completed before the re-read; prove the extra RTT is necessary and sufficient.
- Clean-up:
  - remove dead code;
  - a `Faunus/Main.lean` listing the headline theorems;
  - a doc page mapping each paper claim to its Lean theorem, with deviations and errata.

## Risks and mitigations
- **The Week 4 invariant is the hard part.** Mitigation: Week 2 already proves the single-leaf version. Week 3 SMOs are proved sequentially first, then lifted.
- **Linearizability proofs over unbounded clients** get heavy. Mitigation: prove refinement to an atomic spec with stuttering, and derive linearizability once, generically, in the framework.
- **Mathlib churn.** The toolchain and Mathlib are pinned (`lean-toolchain`, `lakefile.toml`). Bump them deliberately, not mid-week.
