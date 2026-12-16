module

public import Faunus.System.Safety

/-!
# The abstraction function

`absMem σ : KVMap K V` is the key-value map that a memory state represents:
* `k ↦ v` iff some live leaf has an occupied block that points to a KV-item `(k, v)`;
* `k ↦ none` if there is no such block.

It is well-defined (`absMem_eq_some`) when every key has at most one copy (`NoDup`). That
holds in every execution without overlapping inserts of the same key (`Faunus.Sys.LInv`).

This file proves the per-snapshot facts the linearization proof needs: what a client reads
from a valid leaf is exactly `absMem` (`readResult_eq_absMem`, `findHit_none_iff`).
-/

@[expose] public section

namespace Faunus.Sys

open Faunus.Spec

variable {C : ℕ} {K V : Type} [LinearOrder K] {fpOf : K → Fingerprint}

/-- Block `j` of leaf `L` is a live copy of `k ↦ v`. -/
def HasCopy (σ : State C K V) (k : K) (L : ℕ) (j : Fin C) (v : V) : Prop :=
  (σ.leaves L).live = true ∧ (σ.blk L j).free = false ∧ σ.items (σ.blk L j).ptr = some (k, v)

/-- Some block holds a live copy of `k ↦ v`. -/
def Copies (σ : State C K V) (k : K) (v : V) : Prop := ∃ L j, HasCopy σ k L j v

/-- Pick a value satisfying `P`, if any. -/
noncomputable def pick (P : V → Prop) : Option V :=
  open Classical in if h : ∃ v, P v then some (Classical.choose h) else none

/-- **The abstraction function.** -/
noncomputable def absMem (σ : State C K V) : KVMap K V := fun k => pick (Copies σ k)

/-- At most one copy of each key. -/
def NoDup (σ : State C K V) : Prop :=
  ∀ k L j v L' j' v', HasCopy σ k L j v → HasCopy σ k L' j' v' → L = L' ∧ j = j'

theorem NoDup.val_eq {σ : State C K V} (h : NoDup σ) {k L j v L' j' v'}
    (h₁ : HasCopy σ k L j v) (h₂ : HasCopy σ k L' j' v') : v = v' := by
  obtain ⟨rfl, rfl⟩ := h _ _ _ _ _ _ _ h₁ h₂
  have := h₁.2.2.symm.trans h₂.2.2
  simpa using this

theorem absMem_eq_some {σ : State C K V} (h : NoDup σ) {k L j v} (hc : HasCopy σ k L j v) :
    absMem σ k = some v := by
  have hex : ∃ v, Copies σ k v := ⟨v, L, j, hc⟩
  unfold absMem pick
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  obtain ⟨L', j', hc'⟩ := Classical.choose_spec hex
  exact congrArg some (h.val_eq hc' hc)

theorem absMem_eq_none {σ : State C K V} {k : K} (hn : ∀ L j v, ¬ HasCopy σ k L j v) :
    absMem σ k = none := by
  unfold absMem pick
  rw [dite_eq_right_of_eq_false (eq_false fun ⟨v, L, j, hc⟩ => hn L j v hc)]

theorem absMem_congr {σ σ' : State C K V} (h : ∀ k v, Copies σ' k v ↔ Copies σ k v) :
    absMem σ' = absMem σ := by
  funext k
  have : Copies σ' k = Copies σ k := funext fun v => propext (h k v)
  simp only [absMem, this]

theorem copies_of_hasCopy_iff {σ σ' : State C K V}
    (h : ∀ k L j v, HasCopy σ' k L j v ↔ HasCopy σ k L j v) (k : K) (v : V) :
    Copies σ' k v ↔ Copies σ k v := by
  simp only [Copies, h]

/-- The empty store. -/
theorem absMem_init : absMem (init : State C K V) = KVMap.empty := by
  funext k
  refine absMem_eq_none fun L j v hc => ?_
  have := hc.2.1
  rw [init_blk] at this
  simp at this

/-! ### What a client sees in a valid leaf -/

theorem MemInv.hasCopy_target {σ : State C K V} (h : MemInv fpOf σ) {k L j v}
    (hc : HasCopy σ k L j v) : Target σ L k ∧ (σ.blk L j).fp = fpOf k := by
  obtain ⟨k', v', hkv, hfp, hT⟩ := h.occ L j hc.2.1
  rw [hc.2.2] at hkv
  cases hkv
  exact ⟨hT, hfp⟩

/-- A hit in a valid leaf is a copy. -/
theorem hit_hasCopy {σ : State C K V} {L : ℕ} {k : K} {j : Fin C} (hT : Target σ L k)
    (hit : IsHit fpOf σ L k j) : ∃ v, HasCopy σ k L j v ∧ valAt σ L j = some v := by
  obtain ⟨hf, -, hkey⟩ := hit
  obtain ⟨x, hx, hxk⟩ := Option.map_eq_some_iff.1 hkey
  obtain ⟨k', v⟩ := x
  simp only at hxk; subst hxk
  exact ⟨v, ⟨hT.1, hf, hx⟩, by simp [valAt, hx]⟩

/-- A copy anywhere is a hit in every valid leaf for its key. -/
theorem MemInv.hit_of_hasCopy {σ : State C K V} (h : MemInv fpOf σ) {L L' : ℕ} {k : K}
    {j : Fin C} {v : V} (hT : Target σ L k) (hc : HasCopy σ k L' j v) :
    L' = L ∧ IsHit fpOf σ L k j := by
  obtain ⟨hT', hfp⟩ := h.hasCopy_target hc
  have := h.disjoint L' L k hT' hT
  subst this
  exact ⟨rfl, hc.2.1, hfp, by simp [hc.2.2]⟩

theorem findHit_none_iff {σ : State C K V} (h : MemInv fpOf σ) {L : ℕ} {k : K}
    (hT : Target σ L k) : findHit fpOf σ L k = none ↔ ∀ L' j v, ¬ HasCopy σ k L' j v := by
  constructor
  · intro hn L' j v hc
    have hit := (h.hit_of_hasCopy hT hc).2
    unfold findHit at hn
    rw [dite_eq_left_of_eq_true (eq_true ⟨j, hit⟩)] at hn
    cases hn
  · intro hn
    unfold findHit
    refine dite_eq_right_of_eq_false (eq_false ?_)
    rintro ⟨j, hit⟩
    obtain ⟨v, hc, -⟩ := hit_hasCopy hT hit
    exact hn L j v hc

/-- **Reads return the abstract value.** A snapshot of a valid leaf gives exactly
`absMem σ k`. -/
theorem readResult_eq_absMem {σ : State C K V} (h : MemInv fpOf σ) (hd : NoDup σ) {L : ℕ}
    {k : K} (hT : Target σ L k) : readResult fpOf σ L k = absMem σ k := by
  cases hf : findHit fpOf σ L k with
  | none =>
    rw [absMem_eq_none ((findHit_none_iff h hT).1 hf)]
    simp [readResult, hf]
  | some j =>
    obtain ⟨v, hc, hv⟩ := hit_hasCopy hT (findHit_spec hf)
    rw [absMem_eq_some hd hc]
    simp [readResult, hf, hv]

theorem absMem_of_findHit_some {σ : State C K V} (hd : NoDup σ) {L : ℕ} {k : K} {j : Fin C}
    (hT : Target σ L k) (hf : findHit fpOf σ L k = some j) : ∃ v, absMem σ k = some v := by
  obtain ⟨v, hc, -⟩ := hit_hasCopy hT (findHit_spec hf)
  exact ⟨v, absMem_eq_some hd hc⟩

theorem absMem_of_findHit_none {σ : State C K V} (h : MemInv fpOf σ) {L : ℕ} {k : K}
    (hT : Target σ L k) (hf : findHit fpOf σ L k = none) : absMem σ k = none :=
  absMem_eq_none ((findHit_none_iff h hT).1 hf)

/-! ### Copies under single-block writes -/

theorem hasCopy_setOcc (σ : State C K V) (L : ℕ) (j : Fin C) (f : Fingerprint) (p : ℕ)
    (k' : K) (L' : ℕ) (j' : Fin C) (v' : V) :
    HasCopy (σ.setBlk L j (.occ f p)) k' L' j' v' ↔
      (L' = L ∧ j' = j ∧ (σ.leaves L).live = true ∧ σ.items p = some (k', v')) ∨
        (¬ (L' = L ∧ j' = j) ∧ HasCopy σ k' L' j' v') := by
  unfold HasCopy
  simp only [State.leaves_setBlk_live, State.blk_setBlk, State.setBlk_items]
  by_cases hc : L' = L ∧ j' = j
  · obtain ⟨rfl, rfl⟩ := hc; simp
  · simp only [hc, ↓reduceIte, not_false_eq_true, true_and]
    exact ⟨Or.inr, fun h => h.elim (fun ⟨h1, h2, _⟩ => absurd ⟨h1, h2⟩ hc) id⟩

theorem hasCopy_setFreed (σ : State C K V) (L : ℕ) (j : Fin C) (τ : ℕ) (k' : K) (L' : ℕ)
    (j' : Fin C) (v' : V) :
    HasCopy (σ.setBlk L j (.freed τ)).bump k' L' j' v' ↔
      ¬ (L' = L ∧ j' = j) ∧ HasCopy σ k' L' j' v' := by
  unfold HasCopy
  simp only [State.bump_leaves, State.blk_bump, State.bump_items, State.leaves_setBlk_live,
    State.blk_setBlk, State.setBlk_items]
  by_cases hc : L' = L ∧ j' = j
  · obtain ⟨rfl, rfl⟩ := hc; simp
  · simp only [hc, ↓reduceIte, not_false_eq_true, true_and]

end Faunus.Sys

end
