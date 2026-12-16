# faunus-formalization

A Lean 4 formalization of **Faunus**, an IDU lock-free distributed B+Tree for RDMA-based
disaggregated memory, with machine-checked proofs of its correctness and coherence under
concurrent access by many clients.

* Plan: [docs/PLAN.md](docs/PLAN.md)
* Paper claims and the Lean theorems that cover them: [docs/PAPER_MAP.md](docs/PAPER_MAP.md)

## Build

Requires [elan](https://github.com/leanprover/elan). The toolchain is pinned in `lean-toolchain`.

```sh
lake exe cache get   # download prebuilt Mathlib (once, and after Mathlib bumps)
lake build           # build everything and run the axiom audit
```

`lake build` fails if any theorem depends on `sorry` or on native-code-trusting tactics
(`native_decide`, `bv_decide`). See `FaunusAudit.lean`.

## Layout

| Path | Contents |
|---|---|
| `Faunus/Basic.lean` | Parameters (`C`, watermarks), fence keys |
| `Faunus/Layout/` | Bit-level KV-block layout; leaf nodes |
| `Faunus/Model/` | Word-level RDMA verbs |
| `Faunus/Spec/` | Sequential KV-store specification |
| `Faunus/Framework/` | Generic linearizability (linearization-point form) |
| `Faunus/System/` | The concurrent system: state, steps, safety invariant, split, abstraction, linearizability, progress |
| `Faunus/Probability.lean` | Random-refill collision probability |
| `Faunus/Main.lean` | **Headline theorems** |
| `Faunus/Examples.lean` | Concrete instances checked by the kernel |
| `FaunusAudit.lean` | Axiom audit over every `Faunus.*` theorem |

## Results

See `Faunus/Main.lean`:

* `safety`: the global invariant holds in every reachable state;
* `locks_only_smo`: only SMO entities ever hold locks (IDU lock-freedom);
* `linearizable`: linearizability against the sequential KV-store, assuming no two
  clients concurrently insert the same key;
* `smo_isolation`, `smo_wait_free`: SMOs are isolated from all other threads and never wait;
* `delete_obstruction_free` (and `solo_read` / `solo_update` / `solo_insert`): clients finish
  when running alone;
* `refill_collision`: a stale CAS succeeds spuriously with probability 2⁻⁶².
