module

public import Faunus.System.Safety

/-!
# A concrete leaf split satisfies the restructuring specification (§3.3)

`splitState σ e L m` is the state after SMO entity `e` splits leaf `L`, with fences
`[lo, hi)`, at key `m`:
* `L` keeps the keys `< m`; its fences become `[lo, m)`;
* a new leaf (the first unallocated id) gets the keys `≥ m` and fences `[m, hi)`;
* each occupied block keeps its index and moves to the side its key belongs to;
* every other block of both leaves is refilled with a fresh tag;
* both leaves stay node-locked, with every block locked, until the unlocking phase.

`split_restructure` shows this satisfies `Restructure`. So the `smoRestructure` step of the
model includes the paper's split, and the restructuring spec is satisfiable.
-/

@[expose] public section

namespace Faunus.Sys

variable {C : ℕ} {K V : Type} [LinearOrder K] {fpOf : K → Fingerprint}

/-- Block `j` of `L` is occupied and its key is `≥ m`: it moves to the new leaf. -/
def GoesRight (σ : State C K V) (L : ℕ) (m : K) (j : Fin C) : Prop :=
  (σ.blk L j).free = false ∧ ∃ x, σ.items (σ.blk L j).ptr = some x ∧ m ≤ x.1

/-- Block `j` of `L` is occupied and stays in `L`. -/
def StaysLeft (σ : State C K V) (L : ℕ) (m : K) (j : Fin C) : Prop :=
  (σ.blk L j).free = false ∧ ¬ GoesRight σ L m j

/-- A block with its lock bit set. -/
def Blk.lk (b : Blk) : Blk := { b with lock := true }

open Classical in
/-- The two leaves after the split. -/
noncomputable def splitLeft (σ : State C K V) (L : ℕ) (m : K) : LeafSt C K :=
  ⟨true, true, ⟨(σ.leaves L).fences.low, (m : WithTop K)⟩,
    fun j => if StaysLeft σ L m j then (σ.blk L j).lk else ⟨true, true, 0, σ.next + j⟩⟩

open Classical in
noncomputable def splitRight (σ : State C K V) (L : ℕ) (m : K) : LeafSt C K :=
  ⟨true, true, ⟨(m : WithBot K), (σ.leaves L).fences.high⟩,
    fun j => if GoesRight σ L m j then (σ.blk L j).lk else ⟨true, true, 0, σ.next + C + j⟩⟩

/-- The state after SMO entity `e` splits leaf `L` at key `m`. -/
noncomputable def splitState (σ : State C K V) (e L : ℕ) (m : K) : State C K V where
  leaves := fun X => if X = L then splitLeft σ L m
    else if X = σ.nextLeaf then splitRight σ L m else σ.leaves X
  items := σ.items
  next := σ.next + 2 * C
  nextLeaf := σ.nextLeaf + 1
  clients := σ.clients
  smos := Function.update σ.smos e
    (.unlocking ({L} ∪ {σ.nextLeaf}) (allBlocks ({L} ∪ {σ.nextLeaf})))

/-- **A split is a correct restructuring.** Preconditions: the state is well-formed, `L` is
a live, allocated leaf, and the split key lies within `L`'s fences. -/
theorem split_restructure {σ : State C K V} (hm : MemInv fpOf σ) {e L : ℕ} {m : K}
    (hlive : (σ.leaves L).live = true) (hlo : (σ.leaves L).fences.low ≤ (m : WithBot K))
    (hhi : (m : WithTop K) ≤ (σ.leaves L).fences.high) :
    Restructure σ (splitState σ e L m) e {L} {σ.nextLeaf} := by
  classical
  have hLlt : L < σ.nextLeaf := hm.lt_nextLeaf hlive
  have hne : σ.nextLeaf ≠ L := by omega
  set R := σ.nextLeaf with hR
  have lv : ∀ X, (splitState σ e L m).leaves X =
      if X = L then splitLeft σ L m else if X = R then splitRight σ L m else σ.leaves X :=
    fun X => rfl
  have bL : ∀ j, (splitState σ e L m).blk L j =
      if StaysLeft σ L m j then (σ.blk L j).lk else ⟨true, true, 0, σ.next + j⟩ := fun j => by
    simp [State.blk, lv, splitLeft]
  have bR : ∀ j, (splitState σ e L m).blk R j =
      if GoesRight σ L m j then (σ.blk L j).lk else ⟨true, true, 0, σ.next + C + j⟩ :=
    fun j => by simp [State.blk, lv, splitRight, hne]
  have fL : (splitState σ e L m).leaves L = splitLeft σ L m := by simp [lv]
  have fR : (splitState σ e L m).leaves R = splitRight σ L m := by simp [lv, hne]
  -- the key of an occupied block of `L`, and its position relative to the fences
  have keyOf : ∀ j, (σ.blk L j).free = false → ∃ k v,
      σ.items (σ.blk L j).ptr = some (k, v) ∧ (σ.leaves L).fences.Covers k := fun j hf => by
    obtain ⟨k, v, hkv, -, hT⟩ := hm.occ L j hf
    exact ⟨k, v, hkv, hT.2⟩
  have memJob : ∀ X, X ∈ ({L} ∪ {R} : Finset ℕ) ↔ X = L ∨ X = R := by simp
  refine ⟨?_, rfl, rfl, rfl, by simp [splitState], by simp [splitState], ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro X h₁ h₂
    simp only [Finset.mem_singleton] at h₁ h₂
    simp [lv, h₁, h₂]
  · intro X hX; simp only [Finset.mem_singleton] at hX; subst hX
    exact ⟨le_refl _, by simp [splitState]; omega⟩
  · intro X hX
    rcases (memJob X).1 hX with rfl | rfl
    · refine ⟨by simp [fL, splitLeft], fun j => ?_⟩; rw [bL]; split_ifs <;> rfl
    · refine ⟨by simp [fR, splitRight], fun j => ?_⟩; rw [bR]; split_ifs <;> rfl
  · intro X hX j hf
    have hj := j.isLt
    rcases (memJob X).1 hX with rfl | rfl
    · rw [bL] at hf ⊢; split_ifs at hf ⊢ with hs
      · simp [Blk.lk, hs.1] at hf
      · simp [splitState]; omega
    · rw [bR] at hf ⊢; split_ifs at hf ⊢ with hs
      · simp [Blk.lk, hs.1] at hf
      · simp [splitState]; omega
  · intro X hX j hf
    rcases (memJob X).1 hX with rfl | rfl
    · rw [bL] at hf ⊢; split_ifs at hf ⊢ with hs
      · exact ⟨X, by simp, j, hs.1, rfl, rfl⟩
    · rw [bR] at hf ⊢; split_ifs at hf ⊢ with hs
      · exact ⟨L, by simp, j, hs.1, rfl, rfl⟩
  · intro X hX j hf
    simp only [Finset.mem_singleton] at hX; subst hX
    by_cases hr : GoesRight σ X m j
    · exact ⟨R, by simp, j, by simpa [bR, hr, Blk.lk] using hf, by simp [bR, hr, Blk.lk]⟩
    · have hs : StaysLeft σ X m j := ⟨hf, hr⟩
      exact ⟨X, by simp, j, by simpa [bL, hs, Blk.lk] using hf, by simp [bL, hs, Blk.lk]⟩
  · intro X hX j X' hX' j' hf hf' hp
    -- both blocks are copies of blocks of `L`; pointer injectivity in `σ` gives `j = j'`
    have origin : ∀ Y ∈ ({L} ∪ {R} : Finset ℕ), ∀ i,
        ((splitState σ e L m).blk Y i).free = false →
        (σ.blk L i).free = false ∧ ((splitState σ e L m).blk Y i).ptr = (σ.blk L i).ptr ∧
          (Y = L → StaysLeft σ L m i) ∧ (Y = R → GoesRight σ L m i) := by
      intro Y hY i hfi
      rcases (memJob Y).1 hY with rfl | rfl
      · rw [bL] at hfi ⊢; split_ifs at hfi ⊢ with hs
        · exact ⟨hs.1, rfl, fun _ => hs, fun h => absurd h (Ne.symm hne)⟩
      · rw [bR] at hfi ⊢; split_ifs at hfi ⊢ with hs
        · exact ⟨hs.1, rfl, fun h => absurd h hne, fun _ => hs⟩
    obtain ⟨o₁, p₁, l₁, r₁⟩ := origin X hX j hf
    obtain ⟨o₂, p₂, l₂, r₂⟩ := origin X' hX' j' hf'
    have hjj := (hm.inj L j L j' o₁ o₂ (p₁ ▸ p₂ ▸ hp)).2
    subst hjj
    refine ⟨?_, rfl⟩
    rcases (memJob X).1 hX with rfl | rfl <;> rcases (memJob X').1 hX' with h' | h'
    · exact h'.symm
    · exact absurd (r₂ h') (l₁ rfl).2
    · exact absurd (r₁ rfl) (l₂ h').2
    · exact h'.symm
  · intro X hX j hf
    rcases (memJob X).1 hX with rfl | rfl
    · rw [bL] at hf ⊢; split_ifs at hf ⊢ with hs
      · refine ⟨by simp [fL, splitLeft], fun k v hkv => ?_⟩
        obtain ⟨k', v', hkv', hcov⟩ := keyOf j hs.1
        simp only [Blk.lk] at hkv
        rw [hkv] at hkv'; cases hkv'
        rw [fL]
        refine ⟨hcov.1, ?_⟩
        simp only [splitLeft, WithTop.coe_lt_coe]
        by_contra hk
        exact hs.2 ⟨hs.1, (k, v), hkv, not_lt.1 hk⟩
    · rw [bR] at hf ⊢; split_ifs at hf ⊢ with hs
      · refine ⟨by simp [fR, splitRight], fun k v hkv => ?_⟩
        obtain ⟨k', v', hkv', hcov⟩ := keyOf j hs.1
        simp only [Blk.lk] at hkv
        rw [hkv] at hkv'; cases hkv'
        rw [fR]
        obtain ⟨x, hx, hmx⟩ := hs.2
        rw [hkv] at hx; cases hx
        exact ⟨by simpa [splitRight] using hmx, hcov.2⟩
  · intro k
    constructor
    · rintro ⟨X, hX, hlv, hcov⟩
      simp only [Finset.mem_singleton] at hX; subst hX
      by_cases hk : k < m
      · exact ⟨X, by simp, by simp [fL, splitLeft], by
          rw [fL]; exact ⟨hcov.1, by simpa [splitLeft] using hk⟩⟩
      · exact ⟨R, by simp, by simp [fR, splitRight], by
          rw [fR]; exact ⟨by simpa [splitRight] using not_lt.1 hk, hcov.2⟩⟩
    · rintro ⟨X, hX, -, hcov⟩
      refine ⟨L, by simp, hlive, ?_⟩
      rcases (memJob X).1 hX with rfl | rfl
      · rw [fL] at hcov
        exact ⟨hcov.1, lt_of_lt_of_le (by simpa [splitLeft] using hcov.2) hhi⟩
      · rw [fR] at hcov
        exact ⟨le_trans hlo (by simpa [splitRight] using hcov.1), hcov.2⟩
  · intro X hX X' hX' k _ _ hc hc'
    rcases (memJob X).1 hX with rfl | rfl <;> rcases (memJob X').1 hX' with rfl | rfl
    · rfl
    · exfalso; rw [fL] at hc; rw [fR] at hc'
      have h1 : k < m := by simpa [splitLeft] using hc.2
      have h2 : m ≤ k := by simpa [splitRight] using hc'.1
      exact absurd h2 (not_le.2 h1)
    · exfalso; rw [fR] at hc; rw [fL] at hc'
      have h1 : k < m := by simpa [splitLeft] using hc'.2
      have h2 : m ≤ k := by simpa [splitRight] using hc.1
      exact absurd h2 (not_le.2 h1)
    · rfl

/-- **Splits are steps of the model.** If SMO entity `e` holds exactly leaf `L` and has
locked all its blocks, it can perform the split at any key inside `L`'s fences. -/
theorem split_step {σ : State C K V} (h : Inv fpOf σ) {e L : ℕ} {done : Finset (ℕ × Fin C)}
    {m : K} (he : σ.smos e = .locking {L} done) (hall : allBlocks {L} ⊆ done)
    (hlive : (σ.leaves L).live = true) (hlo : (σ.leaves L).fences.low ≤ (m : WithBot K))
    (hhi : (m : WithTop K) ≤ (σ.leaves L).fences.high) :
    Step fpOf σ none (splitState σ e L m) :=
  .smoRestructure σ _ e {L} {σ.nextLeaf} done he hall (split_restructure h.mem hlive hlo hhi)

end Faunus.Sys

end
