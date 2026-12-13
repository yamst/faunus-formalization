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
| `Faunus/Model/` | RDMA verbs and the system model |
| `Faunus/Spec/` | Sequential KV-store specification |
| `Faunus/Examples.lean` | Concrete instances checked by the kernel |
| `FaunusAudit.lean` | Axiom audit over every `Faunus.*` theorem |
