import Faunus

/-!
# Axiom audit

Every theorem in the `Faunus` namespace may use only Lean's three standard axioms:
`propext`, `Classical.choice` and `Quot.sound`. This file fails to build if any theorem
depends on anything else, in particular on:

* `sorryAx`: an unfinished proof;
* `Lean.ofReduceBool` / `Lean.trustCompiler`, or the `_native` axioms that `native_decide`
  and `bv_decide` produce: proofs that trust compiled code instead of the kernel.

It is a separate library (not a `module`), so it can define a small elaborator without
affecting the main development. `lake build` builds it by default.
-/

open Lean Elab Command

/-- `#audit_axioms N` checks every theorem whose name starts with `N` and errors out on any
non-standard axiom. It reports how many theorems it checked. -/
elab "#audit_axioms " ns:ident : command => do
  let env ← getEnv
  let pre := ns.getId
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  let mut failures : Array MessageData := #[]
  for (n, ci) in env.constants.toList do
    unless pre.isPrefixOf n && ci matches .thmInfo _ do continue
    if n.isInternal then continue
    checked := checked + 1
    let axs ← Lean.collectAxioms n
    let bad := axs.filter (· ∉ allowed)
    unless bad.isEmpty do
      failures := failures.push m!"{n}: {bad.toList}"
  unless failures.isEmpty do
    throwError m!"non-standard axioms used:\n{MessageData.joinSep failures.toList "\n"}"
  if checked == 0 then
    throwError m!"no theorems found under {pre}"
  logInfo m!"axiom audit passed: {checked} theorems under {pre}"

#audit_axioms Faunus
