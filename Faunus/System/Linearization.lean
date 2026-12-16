module

public import Faunus.System.Abstraction

/-!
# Linearizability of Faunus

**Main theorem** (`Faunus.Sys.linearizable`): every execution of the Faunus system in which
no two clients run overlapping inserts of the same key is linearizable with respect to the
sequential KV-store `Faunus.Spec.Op.step`, starting from the empty store.

The assumption (`NCI`) is weaker than "no two overlapping inserts of the same key". It only
forbids two clients from being *between invocation and linearization point* of an insert of
the same key at the same time. With concurrent same-key inserts the strict spec fails: two
inserts of an absent key may both return `true` (§4.5 only repairs the memory afterwards).
`docs/PLAN.md` describes the relaxed spec this would need.

**Proof structure.**
* `LInv`: the safety invariant `Inv`, plus
  - at most one copy per key (`NoDup`);
  - a client about to CAS an insert has seen no copy of its key, and none appeared since
    (`NoCopyPc`);
  - no client ever reaches the duplicate-removal CAS (it needs two copies).
* `LInv.step`: every step preserves `LInv` and relates its label to the abstract state
  (`LabelOK`):
  - a `lin` step changes `absMem` exactly as the spec does and returns its response;
  - every other step leaves `absMem` unchanged;
  - client phases follow the trace automaton of `Faunus.Framework.WellLinearized`.
* `reach_lin`: induction over executions.
-/

@[expose] public section

namespace Faunus.Sys

open Faunus.Spec Faunus.Framework

variable {C : ℕ} {K V : Type} [LinearOrder K]

/-! ### The assumption and the phase map -/

/-- `pc` is an insert of `k` that has not reached its linearization point. -/
def Pc.InsPending (k : K) : Pc C K V → Prop
  | .ready (.insert k' _) _ => k' = k
  | .insCas k' .. => k' = k
  | _ => False

/-- **No concurrent inserts of the same key**: no two clients are, at the same time, between
the invocation and the linearization point of an insert of the same key. -/
def NCI (σ : State C K V) : Prop :=
  ∀ t t' k, t ≠ t' → (σ.clients t).InsPending k → (σ.clients t').InsPending k → False

/-- The phase of the linearization automaton a client's program counter corresponds to. -/
def Pc.phase : Pc C K V → Phase (Op K V) (Resp V)
  | .idle => .idle
  | .ready op _ => .pending op
  | .insCas k v .. => .pending (.insert k v)
  | .dedup k v _ => .linearized (.insert k v) (.done true)
  | .dedupCas k v .. => .linearized (.insert k v) (.done true)
  | .delCas k .. => .pending (.delete k)
  | .updCas k v .. => .pending (.update k v)
  | .ret op r => .linearized op r

/-- The duplicate-removal CAS state. -/
def Pc.isDedupCas : Pc C K V → Bool
  | .dedupCas .. => true
  | _ => false

/-! ### The linearization invariant -/

/-- A client about to CAS block `(L, j)` for an insert of `k`: if the block is unchanged since
it was read, there is still no copy of `k` anywhere. -/
def NoCopyPc (σ : State C K V) : Pc C K V → Prop
  | .insCas k _ _ L j w => (σ.blk L j).unl = w → ∀ L' j' v', ¬ HasCopy σ k L' j' v'
  | _ => True

variable (fpOf : K → Fingerprint) in
/-- The linearization invariant. -/
structure LInv (σ : State C K V) : Prop where
  inv : Inv fpOf σ
  nodup : NoDup σ
  nocopy : ∀ t, NoCopyPc σ (σ.clients t)
  noDedupCas : ∀ t, (σ.clients t).isDedupCas = false

variable {fpOf : K → Fingerprint}

/-- What a step with label `l` from `σ` to `σ'` must satisfy. -/
def LabelOK (σ σ' : State C K V) : Option (Lbl K V) → Prop
  | none => (∀ t, (σ'.clients t).phase = (σ.clients t).phase) ∧ absMem σ' = absMem σ
  | some (.inv t op) => (σ.clients t).phase = .idle ∧ (σ'.clients t).phase = .pending op ∧
      (∀ t', t' ≠ t → σ'.clients t' = σ.clients t') ∧ absMem σ' = absMem σ
  | some (.lin t op r) => (σ.clients t).phase = .pending op ∧
      (σ'.clients t).phase = .linearized op r ∧ (∀ t', t' ≠ t → σ'.clients t' = σ.clients t') ∧
      (op.step (absMem σ)).1 = r ∧ absMem σ' = (op.step (absMem σ)).2
  | some (.res t r) => (∃ op, (σ.clients t).phase = .linearized op r) ∧
      (σ'.clients t).phase = .idle ∧ (∀ t', t' ≠ t → σ'.clients t' = σ.clients t') ∧
      absMem σ' = absMem σ

/-! ### Copies under the state operations -/

@[simp] theorem absMem_setPc (σ : State C K V) (t pc) : absMem (σ.setPc t pc) = absMem σ := rfl

theorem noCopyPc_setPc (σ : State C K V) (t pc pc') :
    NoCopyPc (σ.setPc t pc) pc' ↔ NoCopyPc σ pc' := by
  cases pc' <;> exact Iff.rfl

theorem HasCopy.key_eq {σ : State C K V} {k₁ k₂ : K} {L : ℕ} {j : Fin C} {v₁ v₂ : V}
    (h₁ : HasCopy σ k₁ L j v₁) (h₂ : HasCopy σ k₂ L j v₂) : k₁ = k₂ ∧ v₁ = v₂ := by
  have := h₁.2.2.symm.trans h₂.2.2
  simpa using this

theorem hasCopy_congr {σ σ' : State C K V} (hunl : ∀ L j, (σ'.blk L j).unl = (σ.blk L j).unl)
    (hlive : ∀ L, (σ'.leaves L).live = (σ.leaves L).live) (hitems : σ'.items = σ.items)
    (k : K) (L : ℕ) (j : Fin C) (v : V) : HasCopy σ' k L j v ↔ HasCopy σ k L j v := by
  have hfree : (σ'.blk L j).free = (σ.blk L j).free := by
    simpa using congrArg Blk.free (hunl L j)
  have hptr : (σ'.blk L j).ptr = (σ.blk L j).ptr := by
    simpa using congrArg Blk.ptr (hunl L j)
  simp only [HasCopy, hfree, hptr, hlive, hitems]

theorem noCopyPc_congr {σ σ' : State C K V} (hunl : ∀ L j, (σ'.blk L j).unl = (σ.blk L j).unl)
    (hc : ∀ k L j v, HasCopy σ' k L j v ↔ HasCopy σ k L j v) (pc : Pc C K V) :
    NoCopyPc σ' pc ↔ NoCopyPc σ pc := by
  cases pc <;> simp only [NoCopyPc, hunl, hc]

theorem noDup_congr {σ σ' : State C K V} (hc : ∀ k L j v, HasCopy σ' k L j v ↔ HasCopy σ k L j v) :
    NoDup σ' ↔ NoDup σ := by
  simp only [NoDup, hc]

theorem absMem_eq_of_copies {σ σ' : State C K V} {k : K}
    (h : ∀ v, Copies σ' k v ↔ Copies σ k v) : absMem σ' k = absMem σ k := by
  have : Copies σ' k = Copies σ k := funext fun v => propext (h v)
  simp only [absMem, this]

theorem hasCopy_allocItem {σ : State C K V} (h : MemInv fpOf σ) (x : K × V) (k : K) (L : ℕ)
    (j : Fin C) (v : V) : HasCopy (σ.allocItem x) k L j v ↔ HasCopy σ k L j v := by
  simp only [HasCopy, State.allocItem_leaves, State.blk_allocItem, State.allocItem_items]
  rw [Function.update_of_ne (h.ptr_lt L j).ne]

/-- A hit in any leaf is a copy (an occupied block always lies in a live leaf). -/
theorem MemInv.hit_hasCopy' {σ : State C K V} (h : MemInv fpOf σ) {L : ℕ} {k : K} {j : Fin C}
    (hit : IsHit fpOf σ L k j) : ∃ v, HasCopy σ k L j v := by
  obtain ⟨hf, -, hkey⟩ := hit
  obtain ⟨k', v', hkv, -, hT⟩ := h.occ L j hf
  rw [hkv] at hkey
  have : k' = k := by simpa using hkey
  subst this
  exact ⟨v', hT.1, hf, hkv⟩

theorem NoDup.of_back {σ σ' : State C K V} (hd : NoDup σ) (h' : MemInv fpOf σ')
    (hb : ∀ k L j v, HasCopy σ' k L j v →
      ∃ L₀ j₀, HasCopy σ k L₀ j₀ v ∧ (σ.blk L₀ j₀).ptr = (σ'.blk L j).ptr) : NoDup σ' := by
  intro k L₁ j₁ v₁ L₂ j₂ v₂ h₁ h₂
  obtain ⟨a₁, b₁, c₁, p₁⟩ := hb _ _ _ _ h₁
  obtain ⟨a₂, b₂, c₂, p₂⟩ := hb _ _ _ _ h₂
  obtain ⟨rfl, rfl⟩ := hd _ _ _ _ _ _ _ c₁ c₂
  exact h'.inj _ _ _ _ h₁.2.1 h₂.2.1 (p₁.symm.trans p₂)

/-! #### Writing a copy (insert and update CAS) -/

theorem NoDup.setOcc {σ : State C K V} (hd : NoDup σ) {L : ℕ} {j : Fin C} {k : K} {v : V}
    {p : ℕ} (hp : σ.items p = some (k, v))
    (hno : ∀ L' j' v', HasCopy σ k L' j' v' → L' = L ∧ j' = j) (f : Fingerprint) :
    NoDup (σ.setBlk L j (.occ f p)) := by
  intro k' L₁ j₁ v₁ L₂ j₂ v₂ h₁ h₂
  rw [hasCopy_setOcc] at h₁ h₂
  rcases h₁ with ⟨e₁, f₁, -, hk₁⟩ | ⟨hn₁, hc₁⟩ <;> rcases h₂ with ⟨e₂, f₂, -, hk₂⟩ | ⟨hn₂, hc₂⟩
  · exact ⟨e₁.trans e₂.symm, f₁.trans f₂.symm⟩
  · rw [hp] at hk₁
    simp only [Option.some.injEq, Prod.mk.injEq] at hk₁
    obtain ⟨rfl, rfl⟩ := hk₁
    exact absurd (hno _ _ _ hc₂) hn₂
  · rw [hp] at hk₂
    simp only [Option.some.injEq, Prod.mk.injEq] at hk₂
    obtain ⟨rfl, rfl⟩ := hk₂
    exact absurd (hno _ _ _ hc₁) hn₁
  · exact hd _ _ _ _ _ _ _ hc₁ hc₂

theorem absMem_setOcc {σ : State C K V} {L : ℕ} {j : Fin C} {k : K} {v : V} {p : ℕ}
    {f : Fingerprint} (hd' : NoDup (σ.setBlk L j (.occ f p))) (hlive : (σ.leaves L).live = true)
    (hp : σ.items p = some (k, v)) (hold : ∀ k' v', HasCopy σ k' L j v' → k' = k) :
    absMem (σ.setBlk L j (.occ f p)) = Function.update (absMem σ) k (some v) := by
  funext k'
  by_cases hk : k' = k
  · subst hk
    rw [Function.update_self]
    exact absMem_eq_some hd' ((hasCopy_setOcc _ _ _ _ _ _ _ _ _).2 (Or.inl ⟨rfl, rfl, hlive, hp⟩))
  · rw [Function.update_of_ne hk]
    apply absMem_eq_of_copies
    intro v'
    simp only [Copies, hasCopy_setOcc]
    constructor
    · rintro ⟨L', j', ⟨-, -, -, hk'⟩ | ⟨-, hc⟩⟩
      · rw [hp] at hk'
        simp only [Option.some.injEq, Prod.mk.injEq] at hk'
        exact absurd hk'.1.symm hk
      · exact ⟨L', j', hc⟩
    · rintro ⟨L', j', hc⟩
      refine ⟨L', j', Or.inr ⟨?_, hc⟩⟩
      rintro ⟨rfl, rfl⟩
      exact hk (hold _ _ hc)

theorem NoCopyPc.setOcc {σ : State C K V} {pc : Pc C K V} (h : NoCopyPc σ pc)
    (hp : PcInv σ pc) {L : ℕ} {j : Fin C} {f : Fingerprint} {p : ℕ} {k : K} {v : V}
    (hkv : σ.items p = some (k, v))
    (hkey : ∀ k' v' p' L' j' w', pc = .insCas k' v' p' L' j' w' → k' = k →
      ∃ L₀ j₀ v₀, HasCopy σ k L₀ j₀ v₀) :
    NoCopyPc (σ.setBlk L j (.occ f p)) pc := by
  cases pc with
  | insCas k' v' p' L' j' w' =>
    simp only [NoCopyPc] at h ⊢
    intro hw L'' j'' v'' hc
    have hw' : (σ.blk L' j').unl = w' := by
      simp only [State.blk_setBlk] at hw
      split_ifs at hw with hc'
      · exfalso
        have := hp.2.2.1
        rw [← hw] at this
        simp at this
      · exact hw
    rw [hasCopy_setOcc] at hc
    rcases hc with ⟨-, -, -, hk⟩ | ⟨-, hc⟩
    · rw [hkv] at hk
      simp only [Option.some.injEq, Prod.mk.injEq] at hk
      obtain ⟨L₀, j₀, v₀, h₀⟩ := hkey _ _ _ _ _ _ rfl hk.1.symm
      exact h hw' _ _ _ (hk.1 ▸ h₀)
    · exact h hw' _ _ _ hc
  | _ => trivial

/-! #### Freeing a block (delete CAS) -/

theorem NoDup.setFreed {σ : State C K V} (hd : NoDup σ) (L : ℕ) (j : Fin C) (τ : ℕ) :
    NoDup (σ.setBlk L j (.freed τ)).bump := by
  intro k L₁ j₁ v₁ L₂ j₂ v₂ h₁ h₂
  rw [hasCopy_setFreed] at h₁ h₂
  exact hd _ _ _ _ _ _ _ h₁.2 h₂.2

theorem absMem_setFreed {σ : State C K V} (hd : NoDup σ) {k : K} {L : ℕ} {j : Fin C} {v : V}
    (hc : HasCopy σ k L j v) (τ : ℕ) :
    absMem (σ.setBlk L j (.freed τ)).bump = Function.update (absMem σ) k none := by
  funext k'
  by_cases hk : k' = k
  · subst hk
    rw [Function.update_self]
    apply absMem_eq_none
    intro L' j' v' h'
    rw [hasCopy_setFreed] at h'
    exact h'.1 (hd _ _ _ _ _ _ _ h'.2 hc)
  · rw [Function.update_of_ne hk]
    apply absMem_eq_of_copies
    intro v'
    simp only [Copies, hasCopy_setFreed]
    constructor
    · rintro ⟨L', j', -, h⟩
      exact ⟨L', j', h⟩
    · rintro ⟨L', j', h⟩
      refine ⟨L', j', ?_, h⟩
      rintro ⟨rfl, rfl⟩
      exact hk (h.key_eq hc).1

theorem NoCopyPc.setFreed {σ : State C K V} {pc : Pc C K V} (h : NoCopyPc σ pc)
    (hp : PcInv σ pc) (L : ℕ) (j : Fin C) : NoCopyPc (σ.setBlk L j (.freed σ.next)).bump pc := by
  cases pc with
  | insCas k v p L' j' w =>
    simp only [NoCopyPc] at h ⊢
    intro hw L'' j'' v'' hc
    rw [hasCopy_setFreed] at hc
    refine h ?_ _ _ _ hc.2
    simp only [State.blk_bump, State.blk_setBlk] at hw
    split_ifs at hw with hc'
    · exfalso
      have := hp.2.2.2.2.1
      rw [← hw] at this
      simp at this
    · exact hw
  | _ => trivial

/-! #### Restructuring -/

section Restructure

variable {σ σ' : State C K V} {e : ℕ} {Ls N : Finset ℕ}

theorem Restructure.hasCopy_back (h : MemInv fpOf σ) (R : Restructure σ σ' e Ls N) {k : K}
    {L : ℕ} {j : Fin C} {v : V} (hc : HasCopy σ' k L j v) :
    ∃ L₀ j₀, HasCopy σ k L₀ j₀ v ∧ (σ.blk L₀ j₀).ptr = (σ'.blk L j).ptr := by
  by_cases hJ : L ∈ Ls ∪ N
  · obtain ⟨L₀, -, j₀, hf₀, hp₀, -⟩ := R.moved L hJ j hc.2.1
    obtain ⟨_, _, _, _, hT⟩ := h.occ L₀ j₀ hf₀
    refine ⟨L₀, j₀, ⟨hT.1, hf₀, ?_⟩, hp₀⟩
    rw [hp₀, ← R.items]
    exact hc.2.2
  · rw [Finset.mem_union, not_or] at hJ
    refine ⟨L, j, ?_, by rw [R.blk_frame hJ.1 hJ.2]⟩
    simpa only [HasCopy, R.blk_frame hJ.1 hJ.2, R.frame L hJ.1 hJ.2, R.items] using hc

theorem Restructure.hasCopy_fwd (h : MemInv fpOf σ) (R : Restructure σ σ' e Ls N) {k : K}
    {L₀ : ℕ} {j₀ : Fin C} {v : V} (hc : HasCopy σ k L₀ j₀ v) : ∃ L j, HasCopy σ' k L j v := by
  by_cases hL : L₀ ∈ Ls
  · obtain ⟨L, hL', j, hf, hp⟩ := R.kept L₀ hL j₀ hc.2.1
    exact ⟨L, j, (R.placed L hL' j hf).1, hf, by rw [R.items, hp]; exact hc.2.2⟩
  · have hN : L₀ ∉ N := fun hN =>
      absurd (R.new_range L₀ hN).1 (Nat.not_le.2 (h.lt_nextLeaf hc.1))
    exact ⟨L₀, j₀, by simpa only [HasCopy, R.blk_frame hL hN, R.frame L₀ hL hN, R.items] using hc⟩

/-- Restructuring moves copies but neither creates nor destroys them. -/
theorem Restructure.copies (h : MemInv fpOf σ) (R : Restructure σ σ' e Ls N) (k : K) (v : V) :
    Copies σ' k v ↔ Copies σ k v := by
  constructor
  · rintro ⟨L, j, hc⟩
    obtain ⟨L₀, j₀, hc₀, -⟩ := R.hasCopy_back h hc
    exact ⟨L₀, j₀, hc₀⟩
  · rintro ⟨L₀, j₀, hc⟩
    exact R.hasCopy_fwd h hc

theorem NoCopyPc.restructure {pc : Pc C K V} (h : NoCopyPc σ pc) (hp : PcInv σ pc)
    (hm : MemInv fpOf σ) (R : Restructure σ σ' e Ls N) : NoCopyPc σ' pc := by
  cases pc with
  | insCas k v p L j w =>
    simp only [NoCopyPc] at h ⊢
    intro hw L' j' v' hc
    obtain ⟨L₀, j₀, hc₀, -⟩ := R.hasCopy_back hm hc
    refine h ?_ _ _ _ hc₀
    by_cases hJ : L ∈ Ls ∪ N
    · exfalso
      cases hf : (σ'.blk L j).free
      · have := hp.2.2.1
        rw [← hw] at this
        simp [hf] at this
      · have h1 := (R.fresh L hJ j hf).1
        have h2 := hp.2.2.2.2.1
        rw [← hw] at h2
        simp only [Blk.unl_ptr] at h2
        omega
    · rw [Finset.mem_union, not_or] at hJ
      rwa [R.blk_frame hJ.1 hJ.2] at hw
  | _ => trivial

end Restructure

/-! ### Building the invariant for steps -/

theorem clients_setPc_ne {σ σ₁ : State C K V} (hcl : σ₁.clients = σ.clients) {t t' : ℕ}
    {pc : Pc C K V} (ht : t' ≠ t) : (σ₁.setPc t pc).clients t' = σ.clients t' := by
  simp [ht, hcl]

theorem phase_setPc {σ σ₁ : State C K V} (hcl : σ₁.clients = σ.clients) {t : ℕ}
    {pc : Pc C K V} (hph : pc.phase = (σ.clients t).phase) (t' : ℕ) :
    ((σ₁.setPc t pc).clients t').phase = (σ.clients t').phase := by
  by_cases ht : t' = t
  · subst ht; simpa using hph
  · rw [clients_setPc_ne hcl ht]

/-- A client step: memory becomes `σ₁`, then client `t` moves to `pc`. -/
theorem LInv.of_setPc {σ σ₁ : State C K V} (h : LInv fpOf σ) {t : ℕ} {pc : Pc C K V}
    (hinv : Inv fpOf (σ₁.setPc t pc)) (hnd : NoDup σ₁)
    (hother : ∀ t', t' ≠ t → NoCopyPc σ₁ (σ.clients t')) (hcl : σ₁.clients = σ.clients)
    (hnc : NoCopyPc σ₁ pc) (hdc : pc.isDedupCas = false) : LInv fpOf (σ₁.setPc t pc) where
  inv := hinv
  nodup := hnd
  nocopy t' := by
    rw [noCopyPc_setPc]
    by_cases ht : t' = t
    · subst ht; simpa using hnc
    · rw [State.setPc_clients, Function.update_of_ne ht, hcl]; exact hother t' ht
  noDedupCas t' := by
    by_cases ht : t' = t
    · subst ht; simpa using hdc
    · rw [clients_setPc_ne hcl ht]; exact h.noDedupCas t'

/-- An SMO step that only changes lock bits. -/
theorem LInv.of_locks {σ σ' : State C K V} (h : LInv fpOf σ) (hinv : Inv fpOf σ')
    (hcl : σ'.clients = σ.clients) (hunl : ∀ L j, (σ'.blk L j).unl = (σ.blk L j).unl)
    (hlive : ∀ L, (σ'.leaves L).live = (σ.leaves L).live) (hitems : σ'.items = σ.items) :
    LInv fpOf σ' ∧ LabelOK σ σ' none := by
  have hcp := hasCopy_congr hunl hlive hitems
  refine ⟨⟨hinv, (noDup_congr hcp).2 h.nodup, fun t => ?_, fun t => ?_⟩, fun t => by rw [hcl],
    absMem_congr (copies_of_hasCopy_iff hcp)⟩
  · rw [hcl, noCopyPc_congr hunl hcp]; exact h.nocopy t
  · rw [hcl]; exact h.noDedupCas t

/-! ### Preservation -/

/-- **The step lemma.** Under `NCI`, every step preserves the linearization invariant and
behaves as `LabelOK` says. -/
theorem LInv.step {σ σ' : State C K V} {l : Option (Lbl K V)} (h : LInv fpOf σ) (hn : NCI σ)
    (hs : Step fpOf σ l σ') : LInv fpOf σ' ∧ LabelOK σ σ' l := by
  have hinv' := h.inv.step hs
  have hm := h.inv.mem
  cases hs with
  | invoke t op hc =>
    exact ⟨h.of_setPc hinv' h.nodup (fun t' _ => h.nocopy t') rfl trivial rfl,
      by rw [hc]; rfl, by simp [Pc.phase], fun t' ht => clients_setPc_ne rfl ht, rfl⟩
  | alloc t op k v hc hop =>
    have hcp := hasCopy_allocItem hm (k, v)
    have hunl : ∀ L j, ((σ.allocItem (k, v)).blk L j).unl = (σ.blk L j).unl := fun _ _ => rfl
    refine ⟨h.of_setPc hinv' ((noDup_congr hcp).2 h.nodup)
      (fun t' _ => (noCopyPc_congr hunl hcp _).2 (h.nocopy t')) (by simp) trivial rfl,
      phase_setPc (by simp) (by rw [hc]; rfl), ?_⟩
    exact absMem_congr (copies_of_hasCopy_iff hcp)
  | read t k L hc hT =>
    exact ⟨h.of_setPc hinv' h.nodup (fun t' _ => h.nocopy t') rfl trivial rfl,
      by rw [hc]; rfl, by simp [Pc.phase], fun t' ht => clients_setPc_ne rfl ht,
      by simp [readResult_eq_absMem hm h.nodup hT], by simp⟩
  | insFound t k v p L j hc hT _ hf =>
    obtain ⟨v₀, hv⟩ := absMem_of_findHit_some h.nodup hT hf
    exact ⟨h.of_setPc hinv' h.nodup (fun t' _ => h.nocopy t') rfl trivial rfl,
      by rw [hc]; rfl, by simp [Pc.phase], fun t' ht => clients_setPc_ne rfl ht,
      by rw [Op.step_insert_present hv], by rw [Op.step_insert_present hv]; rfl⟩
  | insTry t k v p L j hc hT _ hf _ =>
    exact ⟨h.of_setPc hinv' h.nodup (fun t' _ => h.nocopy t') rfl
      (fun _ => (findHit_none_iff hm hT).1 hf) rfl, phase_setPc rfl (by rw [hc]; rfl), rfl⟩
  | insCasOk t k v p L j w hc hb =>
    have hp := h.inv.pc t
    rw [hc] at hp
    obtain ⟨h1, -, h3, h4, -, h6⟩ := hp
    have hwunl : (σ.blk L j).unl = w := by rw [hb]; cases w; simp_all [Blk.unl]
    have hT : Target σ L k := h6 hwunl
    have hnc := h.nocopy t
    rw [hc] at hnc
    have hno : ∀ L' j' v', ¬ HasCopy σ k L' j' v' := hnc hwunl
    have habs : absMem σ k = none := absMem_eq_none hno
    have hnd' : NoDup (σ.setBlk L j (.occ (fpOf k) p)) :=
      h.nodup.setOcc h1 (fun L' j' v' hc' => absurd hc' (hno L' j' v')) _
    refine ⟨h.of_setPc hinv' hnd' ?_ (by simp) trivial rfl, by rw [hc]; rfl,
      by simp [Pc.phase], fun t' ht => clients_setPc_ne (by simp) ht,
      by rw [Op.step_insert_absent habs], ?_⟩
    · intro t' ht
      refine (h.nocopy t').setOcc (h.inv.pc t') h1 ?_
      intro k' v' p' L' j' w' hpc hk
      exact (hn t t' k (Ne.symm ht) (by rw [hc]; rfl) (by rw [hpc]; exact hk)).elim
    · rw [Op.step_insert_absent habs]
      refine absMem_setOcc hnd' hT.1 h1 (fun k' v' hc' => ?_)
      have := hc'.2.1
      rw [hb, h3] at this
      cases this
  | insCasFail t k v p L j w hc _ =>
    exact ⟨h.of_setPc hinv' h.nodup (fun t' _ => h.nocopy t') rfl trivial rfl,
      phase_setPc rfl (by rw [hc]; rfl), rfl⟩
  | dedupFound t k v L i j hc hij hi hj _ =>
    exfalso
    obtain ⟨vi, hci⟩ := hm.hit_hasCopy' hi
    obtain ⟨vj, hcj⟩ := hm.hit_hasCopy' hj
    exact absurd (h.nodup _ _ _ _ _ _ _ hci hcj).2 (ne_of_lt hij)
  | dedupDone t k v L hc _ =>
    exact ⟨h.of_setPc hinv' h.nodup (fun t' _ => h.nocopy t') rfl trivial rfl,
      phase_setPc rfl (by rw [hc]; rfl), rfl⟩
  | dedupCas t k v L j w hc =>
    exfalso
    have := h.noDedupCas t
    rw [hc] at this
    cases this
  | delFound t k L j hc _ _ _ =>
    exact ⟨h.of_setPc hinv' h.nodup (fun t' _ => h.nocopy t') rfl trivial rfl,
      phase_setPc rfl (by rw [hc]; rfl), rfl⟩
  | delAbsent t k L hc hT _ hf =>
    have hv := absMem_of_findHit_none hm hT hf
    exact ⟨h.of_setPc hinv' h.nodup (fun t' _ => h.nocopy t') rfl trivial rfl,
      by rw [hc]; rfl, by simp [Pc.phase], fun t' ht => clients_setPc_ne rfl ht,
      by rw [Op.step_delete_absent hv], by rw [Op.step_delete_absent hv]; rfl⟩
  | delCasOk t k L j w hc hb =>
    have hp := h.inv.pc t
    rw [hc] at hp
    obtain ⟨-, h2, v₀, h3⟩ := hp
    have hcopy : HasCopy σ k L j v₀ := by
      obtain ⟨_, _, _, _, hT⟩ := hm.occ L j (by rw [hb]; exact h2)
      exact ⟨hT.1, by rw [hb]; exact h2, by rw [hb]; exact h3⟩
    have habs := absMem_eq_some h.nodup hcopy
    refine ⟨h.of_setPc hinv' (h.nodup.setFreed L j _)
      (fun t' _ => (h.nocopy t').setFreed (h.inv.pc t') L j) (by simp) trivial rfl,
      by rw [hc]; rfl, by simp [Pc.phase], fun t' ht => clients_setPc_ne (by simp) ht,
      by rw [Op.step_delete_present habs], ?_⟩
    rw [Op.step_delete_present habs]
    exact absMem_setFreed h.nodup hcopy _
  | delCasFail t k L j w hc _ =>
    exact ⟨h.of_setPc hinv' h.nodup (fun t' _ => h.nocopy t') rfl trivial rfl,
      phase_setPc rfl (by rw [hc]; rfl), rfl⟩
  | updFound t k v p L j hc _ _ _ =>
    exact ⟨h.of_setPc hinv' h.nodup (fun t' _ => h.nocopy t') rfl trivial rfl,
      phase_setPc rfl (by rw [hc]; rfl), rfl⟩
  | updAbsent t k v p L hc hT _ hf =>
    have hv := absMem_of_findHit_none hm hT hf
    exact ⟨h.of_setPc hinv' h.nodup (fun t' _ => h.nocopy t') rfl trivial rfl,
      by rw [hc]; rfl, by simp [Pc.phase], fun t' ht => clients_setPc_ne rfl ht,
      by rw [Op.step_update_absent hv], by rw [Op.step_update_absent hv]; rfl⟩
  | updCasOk t k v p L j w hc hb =>
    have hp := h.inv.pc t
    rw [hc] at hp
    obtain ⟨h1, -, -, h4, v₀, h5⟩ := hp
    have hcopy : HasCopy σ k L j v₀ := by
      obtain ⟨_, _, _, _, hT⟩ := hm.occ L j (by rw [hb]; exact h4)
      exact ⟨hT.1, by rw [hb]; exact h4, by rw [hb]; exact h5⟩
    have habs := absMem_eq_some h.nodup hcopy
    have hnd' : NoDup (σ.setBlk L j (.occ (fpOf k) p)) :=
      h.nodup.setOcc h1 (fun L' j' v' hc' => h.nodup _ _ _ _ _ _ _ hc' hcopy) _
    refine ⟨h.of_setPc hinv' hnd' (fun t' _ => (h.nocopy t').setOcc (h.inv.pc t') h1
        (fun _ _ _ _ _ _ _ _ => ⟨L, j, v₀, hcopy⟩)) (by simp) trivial rfl,
      by rw [hc]; rfl, by simp [Pc.phase], fun t' ht => clients_setPc_ne (by simp) ht,
      by rw [Op.step_update_present habs], ?_⟩
    rw [Op.step_update_present habs]
    exact absMem_setOcc hnd' hcopy.1 h1 (fun k' v' hc' => (hc'.key_eq hcopy).1)
  | updCasFail t k v p L j w hc _ =>
    exact ⟨h.of_setPc hinv' h.nodup (fun t' _ => h.nocopy t') rfl trivial rfl,
      phase_setPc rfl (by rw [hc]; rfl), rfl⟩
  | respond t op r hc =>
    exact ⟨h.of_setPc hinv' h.nodup (fun t' _ => h.nocopy t') rfl trivial rfl,
      ⟨op, by rw [hc]; rfl⟩, by simp [Pc.phase], fun t' ht => clients_setPc_ne rfl ht, rfl⟩
  | smoAcquire e Ls he _ _ =>
    exact h.of_locks hinv' (by simp) (by simp) (by simp) (by simp)
  | smoLock e Ls done L j he hL hj =>
    have hheld : L ∈ (σ.smos e).held := by simp [he, SPc.held, hL]
    have hpre : (σ.blk L j).lock = false := by
      by_contra hc
      have := (h.inv.lock.blk_iff_holder hheld j).1 (by simpa using hc)
      simp [he, SPc.lockedBlocks, hj] at this
    refine h.of_locks hinv' (by simp) ?_ (by simp) (by simp)
    intro L' j'
    simp only [State.blk_setSPc, State.blk_setBlk]
    split_ifs with hc
    · obtain ⟨rfl, rfl⟩ := hc; rw [Blk.faaInc_of_unlocked hpre]; rfl
    · rfl
  | smoRestructure σ₂ e Ls N done he _ R =>
    refine ⟨⟨hinv', h.nodup.of_back hinv'.mem (fun k L j v hc => R.hasCopy_back hm hc),
      fun t => ?_, fun t => ?_⟩, fun t => by rw [R.clients], absMem_congr (R.copies hm)⟩
    · rw [R.clients]; exact (h.nocopy t).restructure (h.inv.pc t) hm R
    · rw [R.clients]; exact h.noDedupCas t
  | smoUnlock e Ls rem L j he hj =>
    have hheld : L ∈ (σ.smos e).held := h.inv.lock.sub e _ (by rw [he]; exact hj)
    have hpre : (σ.blk L j).lock = true :=
      (h.inv.lock.blk_iff_holder hheld j).2 (by rw [he]; exact hj)
    refine h.of_locks hinv' (by simp) ?_ (by simp) (by simp)
    intro L' j'
    simp only [State.blk_setSPc, State.blk_setBlk]
    split_ifs with hc
    · obtain ⟨rfl, rfl⟩ := hc; rw [Blk.faaDec_of_locked hpre]; rfl
    · rfl
  | smoRelease e Ls he =>
    exact h.of_locks hinv' (by simp) (by simp) (by simp) (by simp)

theorem LInv.init : LInv fpOf (init : State C K V) where
  inv := Inv.init
  nodup := fun _ L j _ _ _ _ h _ => by
    have := h.2.1
    rw [init_blk] at this
    cases this
  nocopy _ := trivial
  noDedupCas _ := rfl

/-! ### Linearizability -/

section Trace

variable [DecidableEq V]

/-- The invariant of the linearizability proof: along every `NCI` execution, each client's
automaton phase is its program counter's phase, and the linearization points, run through
the sequential spec, end in the abstract state of the memory. -/
theorem reach_lin {σ : State C K V} {tr : List (Lbl K V)} (h : Reach fpOf NCI σ tr) :
    LInv fpOf σ ∧ (∀ t, phaseAfter t tr = some (σ.clients t).phase) ∧
      runLins Op.step KVMap.empty (lins tr) = some (absMem σ) := by
  induction h with
  | init _ => exact ⟨LInv.init, fun t => rfl, by rw [absMem_init]; rfl⟩
  | @step σ σ' tr l hr hs _ ih =>
    obtain ⟨hL, hph, hrun⟩ := ih
    obtain ⟨hL', hok⟩ := hL.step hr.prop hs
    refine ⟨hL', ?_⟩
    cases l with
    | none =>
      obtain ⟨h1, h2⟩ := hok
      refine ⟨fun t => ?_, ?_⟩
      · simp only [Option.toList_none, List.append_nil]; rw [hph, h1]
      · simp only [Option.toList_none, List.append_nil]; rw [hrun, h2]
    | some l =>
      cases l with
      | inv t op =>
        obtain ⟨h1, h2, h3, h4⟩ := hok
        refine ⟨fun t' => ?_, ?_⟩
        · rw [Option.toList_some, phaseAfter_append, hph]
          by_cases ht : t' = t
          · subst ht; simp [advance, h1, h2]
          · simp [advance, Ne.symm ht, h3 t' ht]
        · rw [Option.toList_some, lins_append]
          have : lins [Label.inv t op] = ([] : List (Op K V × Resp V)) := rfl
          rw [this, List.append_nil, hrun, h4]
      | lin t op r =>
        obtain ⟨h1, h2, h3, h4, h5⟩ := hok
        refine ⟨fun t' => ?_, ?_⟩
        · rw [Option.toList_some, phaseAfter_append, hph]
          by_cases ht : t' = t
          · subst ht; simp [advance, h1, h2]
          · simp [advance, Ne.symm ht, h3 t' ht]
        · rw [Option.toList_some, lins_append]
          have : lins [Label.lin t op r] = [(op, r)] := rfl
          rw [this, ← h4, runLins_snoc _ _ _ _ hrun, h5]
      | res t r =>
        obtain ⟨⟨op, h1⟩, h2, h3, h4⟩ := hok
        refine ⟨fun t' => ?_, ?_⟩
        · rw [Option.toList_some, phaseAfter_append, hph]
          by_cases ht : t' = t
          · subst ht; simp [advance, h1, h2]
          · simp [advance, Ne.symm ht, h3 t' ht]
        · rw [Option.toList_some, lins_append]
          have : lins [Label.res t r] = ([] : List (Op K V × Resp V)) := rfl
          rw [this, List.append_nil, hrun, h4]

/-- **Linearizability (§4.3).** Every execution of Faunus without concurrent inserts of the
same key has a linearizable history with respect to the sequential KV-store, started empty.
This holds for any number of clients and SMO entities, any interleaving of their atomic
steps, and any SMO restructuring that satisfies `Restructure`. -/
theorem linearizable {σ : State C K V} {tr : List (Lbl K V)} (h : Reach fpOf NCI σ tr) :
    Linearizable Op.step KVMap.empty (history tr) := by
  obtain ⟨-, hph, hrun⟩ := reach_lin h
  exact ⟨tr, rfl, fun t => by rw [hph t]; rfl, by unfold Legal; rw [hrun]; rfl⟩

end Trace

end Faunus.Sys

end
