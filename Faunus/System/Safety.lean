module

public import Faunus.System.Invariant

/-!
# The safety invariant holds in every reachable state

`Inv.reach`: for every execution of the Faunus system (any number of clients and SMO
entities, any interleaving, any client stopping at any point), the safety invariant
`Faunus.Sys.Inv` holds in every state.

The proof is by induction on the execution: `Inv.init` and `Inv.step`. The per-step proofs
are grouped by what the step writes:
* a client CAS that publishes an occupied block (`insert`, `update`);
* a client CAS that frees a block with a fresh tag (`delete`, duplicate removal);
* a change that touches only lock bits (SMO lock acquisition, FAA lock/unlock, release);
* an SMO restructuring.
-/

@[expose] public section

namespace Faunus.Sys

open Faunus.Spec

variable {C : ℕ} {K V : Type} [LinearOrder K] {fpOf : K → Fingerprint}

/-! ### Memory well-formedness under client writes -/

theorem Unpub_setOcc {σ : State C K V} {p p' : ℕ} (hu : Unpub σ p') (hne : p ≠ p') (L j f) :
    Unpub (σ.setBlk L j (.occ f p)) p' := by
  intro L' j' hf
  simp only [State.blk_setBlk] at hf ⊢
  split_ifs at hf ⊢
  · simpa using hne
  · exact hu L' j' hf

theorem Unpub_setFreed {σ : State C K V} {p' : ℕ} (hu : Unpub σ p') (L j τ) :
    Unpub (σ.setBlk L j (.freed τ)) p' := by
  intro L' j' hf
  simp only [State.blk_setBlk] at hf ⊢
  split_ifs at hf ⊢
  · simp at hf
  · exact hu L' j' hf

/-- Publishing item `p` (key `k`) in block `j` of a valid leaf `L` keeps memory well-formed. -/
theorem MemInv.setOcc {σ : State C K V} (h : MemInv fpOf σ) {L : ℕ} {j : Fin C} {k : K}
    {v : V} {p : ℕ} (hT : Target σ L k) (hp : σ.items p = some (k, v)) (hun : Unpub σ p) :
    MemInv fpOf (σ.setBlk L j (.occ (fpOf k) p)) where
  ptr_lt := by
    intro L' j'
    simp only [State.blk_setBlk, State.setBlk_next]
    split_ifs
    · simpa using h.lt_of_items hp
    · exact h.ptr_lt L' j'
  items_fresh := by simpa using h.items_fresh
  occ := by
    intro L' j' hf
    simp only [State.blk_setBlk, State.setBlk_items, Target_setBlk] at hf ⊢
    split_ifs at hf ⊢ with hc
    · obtain ⟨rfl, rfl⟩ := hc
      exact ⟨k, v, by simpa using hp, by simp, hT⟩
    · exact h.occ L' j' hf
  free_tag := by
    intro L' j' hf
    simp only [State.blk_setBlk, State.setBlk_items] at hf ⊢
    split_ifs at hf ⊢
    · simp at hf
    · exact h.free_tag L' j' hf
  inj := by
    intro L₁ j₁ L₂ j₂ hf₁ hf₂ hp₁₂
    simp only [State.blk_setBlk] at hf₁ hf₂ hp₁₂
    split_ifs at hf₁ hf₂ hp₁₂ with c₁ c₂ c₂
    · exact ⟨c₁.1.trans c₂.1.symm, c₁.2.trans c₂.2.symm⟩
    · exact absurd (by simpa using hp₁₂.symm) (hun L₂ j₂ hf₂)
    · exact absurd (by simpa using hp₁₂) (hun L₁ j₁ hf₁)
    · exact h.inj L₁ j₁ L₂ j₂ hf₁ hf₂ hp₁₂
  disjoint := by simpa [Target_setBlk] using h.disjoint
  cover := by simpa [Target_setBlk] using h.cover
  unalloc := by
    intro L' hL'
    obtain ⟨h₁, h₂, h₃⟩ := h.unalloc L' (by simpa using hL')
    refine ⟨by simpa using h₁, by simpa using h₂, fun j' => ?_⟩
    simp only [State.blk_setBlk]
    split_ifs with hc
    · exfalso
      have := h.lt_nextLeaf hT.1
      simp only [State.setBlk_nextLeaf] at hL'
      omega
    · exact h₃ j'

/-- Freeing block `j` of leaf `L` with the fresh tag `σ.next` keeps memory well-formed. -/
theorem MemInv.setFreed {σ : State C K V} (h : MemInv fpOf σ) (L : ℕ) (j : Fin C) :
    MemInv fpOf (σ.setBlk L j (.freed σ.next)).bump where
  ptr_lt := by
    intro L' j'
    simp only [State.blk_bump, State.blk_setBlk, State.bump_next, State.setBlk_next]
    split_ifs
    · simp
    · exact Nat.lt_succ_of_lt (h.ptr_lt L' j')
  items_fresh := fun p hp => h.items_fresh p (by simp at hp; omega)
  occ := by
    intro L' j' hf
    simp only [State.blk_bump, State.blk_setBlk, State.bump_items, State.setBlk_items] at hf ⊢
    split_ifs at hf ⊢
    · simp at hf
    · simpa [Target] using h.occ L' j' hf
  free_tag := by
    intro L' j' hf
    simp only [State.blk_bump, State.blk_setBlk, State.bump_items, State.setBlk_items] at hf ⊢
    split_ifs at hf ⊢
    · simpa using h.items_fresh σ.next le_rfl
    · exact h.free_tag L' j' hf
  inj := by
    intro L₁ j₁ L₂ j₂ hf₁ hf₂ hp₁₂
    simp only [State.blk_bump, State.blk_setBlk] at hf₁ hf₂ hp₁₂
    split_ifs at hf₁ hf₂ hp₁₂ <;> first | simp at hf₁ | simp at hf₂ |
      exact h.inj L₁ j₁ L₂ j₂ hf₁ hf₂ hp₁₂
  disjoint := by simpa [Target] using h.disjoint
  cover := by simpa [Target] using h.cover
  unalloc := by
    intro L' hL'
    obtain ⟨h₁, h₂, h₃⟩ := h.unalloc L' (by simpa using hL')
    refine ⟨by simpa using h₁, by simpa using h₂, fun j' => ?_⟩
    simp only [State.blk_bump, State.blk_setBlk]
    split_ifs
    · simp
    · exact h₃ j'

/-- Allocating a fresh KV-item keeps memory well-formed. -/
theorem MemInv.allocItem {σ : State C K V} (h : MemInv fpOf σ) (x : K × V) :
    MemInv fpOf (σ.allocItem x) where
  ptr_lt := fun L j => by simpa using Nat.lt_succ_of_lt (h.ptr_lt L j)
  items_fresh := fun p hp => by
    simp only [State.allocItem_items, State.allocItem_next] at hp ⊢
    rw [Function.update_of_ne (by omega)]
    exact h.items_fresh p (by omega)
  occ := fun L j hf => by
    simp only [State.blk_allocItem, State.allocItem_items] at hf ⊢
    rw [Function.update_of_ne (h.ptr_lt L j).ne]
    simpa [Target] using h.occ L j hf
  free_tag := fun L j hf => by
    simp only [State.blk_allocItem, State.allocItem_items] at hf ⊢
    rw [Function.update_of_ne (h.ptr_lt L j).ne]
    exact h.free_tag L j hf
  inj := by simpa using h.inj
  disjoint := by simpa [Target] using h.disjoint
  cover := by simpa [Target] using h.cover
  unalloc := by simpa using h.unalloc

/-- Memory well-formedness depends only on the unlocked view of blocks, on live/fences,
items, counters, and (for unallocated slots) on the full leaf. -/
theorem MemInv.of_unl {σ σ' : State C K V} (h : MemInv fpOf σ)
    (hunl : ∀ L j, (σ'.blk L j).unl = (σ.blk L j).unl)
    (hlive : ∀ L, (σ'.leaves L).live = (σ.leaves L).live)
    (hfen : ∀ L, (σ'.leaves L).fences = (σ.leaves L).fences)
    (hitems : σ'.items = σ.items) (hnext : σ'.next = σ.next) (hnl : σ'.nextLeaf = σ.nextLeaf)
    (hun : ∀ L, σ.nextLeaf ≤ L → σ'.leaves L = σ.leaves L) : MemInv fpOf σ' := by
  have hfree : ∀ L j, (σ'.blk L j).free = (σ.blk L j).free := fun L j => by
    simpa using congrArg Blk.free (hunl L j)
  have hptr : ∀ L j, (σ'.blk L j).ptr = (σ.blk L j).ptr := fun L j => by
    simpa using congrArg Blk.ptr (hunl L j)
  have hfp : ∀ L j, (σ'.blk L j).fp = (σ.blk L j).fp := fun L j => by
    simpa using congrArg Blk.fp (hunl L j)
  have htg : ∀ L k, Target σ' L k ↔ Target σ L k := fun L k => by
    simp only [Target, hlive, hfen]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro L j; rw [hptr, hnext]; exact h.ptr_lt L j
  · intro p hp; rw [hitems]; exact h.items_fresh p (hnext ▸ hp)
  · intro L j hf; rw [hfree] at hf; simpa [hptr, hfp, hitems, htg] using h.occ L j hf
  · intro L j hf; rw [hfree] at hf; rw [hptr, hitems]; exact h.free_tag L j hf
  · intro L j L' j' hf hf' hp
    rw [hfree] at hf hf'; rw [hptr, hptr] at hp; exact h.inj L j L' j' hf hf' hp
  · intro L L' k hT hT'; exact h.disjoint L L' k ((htg L k).1 hT) ((htg L' k).1 hT')
  · intro k; obtain ⟨L, hL⟩ := h.cover k; exact ⟨L, (htg L k).2 hL⟩
  · intro L hL
    rw [hnl] at hL
    have := h.unalloc L hL
    simpa [State.blk, hun L hL] using this

/-! ### Lock discipline under client writes -/

theorem LockInv.setBlk_same {σ : State C K V} (h : LockInv σ) {L : ℕ} {j : Fin C} {b : Blk}
    (hb : b.lock = (σ.blk L j).lock) : LockInv (σ.setBlk L j b) where
  node := by simpa using h.node
  blk := by
    intro L' j'
    simp only [State.blk_setBlk, State.setBlk_smos]
    split_ifs with hc
    · obtain ⟨rfl, rfl⟩ := hc; rw [hb]; exact h.blk _ _
    · exact h.blk L' j'
  uniq := by simpa using h.uniq
  sub := by simpa using h.sub
  held_alloc := by simpa using h.held_alloc

theorem LockInv.bump {σ : State C K V} (h : LockInv σ) : LockInv σ.bump :=
  ⟨by simpa using h.node, by simpa using h.blk, by simpa using h.uniq, by simpa using h.sub,
    fun e L hL => by simpa using h.held_alloc e L (by simpa using hL)⟩

/-! ### Client knowledge under writes -/

theorem PcInv_setOcc {σ : State C K V} {pc : Pc C K V} (hpc : PcInv σ pc) {L : ℕ} {j : Fin C}
    {f : Fingerprint} {p : ℕ} (hfresh : ∀ p', pc.item? = some p' → p ≠ p') :
    PcInv (σ.setBlk L j (.occ f p)) pc := by
  cases pc with
  | ready op q =>
    cases q with
    | none => simp [PcInv]
    | some p' => exact ⟨by simpa using hpc.1, Unpub_setOcc hpc.2 (hfresh p' rfl) _ _ _⟩
  | insCas k v p' L' j' w =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hpc
    refine ⟨by simpa using h1, Unpub_setOcc h2 (hfresh p' rfl) _ _ _, h3, h4, by simpa using h5, ?_⟩
    intro heq
    simp only [State.blk_setBlk] at heq
    split_ifs at heq
    · subst heq; simp at h3
    · exact (Target_setBlk _ _ _ _ _ _).2 (h6 heq)
  | updCas k v p' L' j' w =>
    obtain ⟨h1, h2, h3⟩ := hpc
    exact ⟨by simpa using h1, Unpub_setOcc h2 (hfresh p' rfl) _ _ _, by simpa using h3⟩
  | delCas k L' j' w => simpa [PcInv] using hpc
  | idle => simp [PcInv]
  | dedup => simp [PcInv]
  | dedupCas => simpa [PcInv] using hpc
  | ret => simp [PcInv]

theorem PcInv_setFreed {σ : State C K V} {pc : Pc C K V} (hpc : PcInv σ pc) (L : ℕ)
    (j : Fin C) : PcInv (σ.setBlk L j (.freed σ.next)).bump pc := by
  cases pc with
  | ready op q =>
    cases q with
    | none => simp [PcInv]
    | some p' =>
      exact ⟨by simpa using hpc.1, by simpa [Unpub] using Unpub_setFreed hpc.2 L j σ.next⟩
  | insCas k v p' L' j' w =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hpc
    refine ⟨by simpa using h1, by simpa [Unpub] using Unpub_setFreed h2 L j σ.next, h3, h4,
      by simp; omega, ?_⟩
    intro heq
    simp only [State.blk_bump, State.blk_setBlk] at heq
    split_ifs at heq
    · subst heq; simp at h5
    · simpa [Target] using h6 heq
  | updCas k v p' L' j' w =>
    obtain ⟨h1, h2, h3⟩ := hpc
    exact ⟨by simpa using h1, by simpa [Unpub] using Unpub_setFreed h2 L j σ.next,
      by simpa using h3⟩
  | delCas k L' j' w => simpa [PcInv] using hpc
  | idle => simp [PcInv]
  | dedup => simp [PcInv]
  | dedupCas => simpa [PcInv] using hpc
  | ret => simp [PcInv]

theorem PcInv_allocItem {σ : State C K V} (h : MemInv fpOf σ) {pc : Pc C K V}
    (hpc : PcInv σ pc) (x : K × V) : PcInv (σ.allocItem x) pc := by
  have hit : ∀ {q : ℕ} {y : K × V}, σ.items q = some y →
      (σ.allocItem x).items q = σ.items q := fun hq => by
    simp only [State.allocItem_items]
    exact Function.update_of_ne (h.lt_of_items hq).ne _ _
  cases pc with
  | ready op q =>
    cases q with
    | none => simp [PcInv]
    | some p' =>
      obtain ⟨⟨k, v, hop, hp⟩, hu⟩ := hpc
      exact ⟨⟨k, v, hop, by rw [hit hp, hp]⟩, by simpa [Unpub] using hu⟩
  | insCas k v p' L' j' w =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hpc
    exact ⟨by rw [hit h1, h1], by simpa [Unpub] using h2, h3, h4, by simp; omega,
      by simpa [Target] using h6⟩
  | updCas k v p' L' j' w =>
    obtain ⟨h1, h2, h3, h4, v₀, h5⟩ := hpc
    exact ⟨by rw [hit h1, h1], by simpa [Unpub] using h2, h3, h4, v₀, by rw [hit h5, h5]⟩
  | delCas k L' j' w =>
    obtain ⟨h1, h2, v₀, h3⟩ := hpc
    exact ⟨h1, h2, v₀, by rw [hit h3, h3]⟩
  | idle => simp [PcInv]
  | dedup => simp [PcInv]
  | dedupCas => simpa [PcInv] using hpc
  | ret => simp [PcInv]

/-- Assemble the invariant after a step that changes thread `t`'s program counter to `new`
(and possibly memory). -/
theorem Inv.of_update {σ σ' : State C K V} (h : Inv fpOf σ) (t : ℕ) (new : Pc C K V)
    (hcl : σ'.clients = Function.update σ.clients t new)
    (hnew : ∀ p, new.item? = some p → ∀ t', t' ≠ t → (σ.clients t').item? ≠ some p)
    (hmem : MemInv fpOf σ') (hlock : LockInv σ')
    (hpc : ∀ t', t' ≠ t → PcInv σ' (σ.clients t')) (hpcn : PcInv σ' new) : Inv fpOf σ' where
  mem := hmem
  lock := hlock
  pc := by
    intro t'
    rw [hcl]
    by_cases ht : t' = t
    · subst ht; simpa using hpcn
    · rw [Function.update_of_ne ht]; exact hpc t' ht
  item_uniq := by
    intro t₁ t₂ p hne h₁ h₂
    rw [hcl] at h₁ h₂
    by_cases e₁ : t₁ = t
    · subst e₁
      rw [Function.update_of_ne (Ne.symm hne)] at h₂
      simp only [Function.update_self] at h₁
      exact hnew p h₁ t₂ (Ne.symm hne) h₂
    · rw [Function.update_of_ne e₁] at h₁
      by_cases e₂ : t₂ = t
      · subst e₂
        simp only [Function.update_self] at h₂
        exact hnew p h₂ t₁ e₁ h₁
      · rw [Function.update_of_ne e₂] at h₂
        exact h.item_uniq _ _ p hne h₁ h₂

/-- An SMO step: clients are unchanged and their knowledge carries over. -/
theorem Inv.of_smo {σ σ' : State C K V} (h : Inv fpOf σ) (hcl : σ'.clients = σ.clients)
    (hmem : MemInv fpOf σ') (hlock : LockInv σ') (hpc : ∀ pc, PcInv σ pc → PcInv σ' pc) :
    Inv fpOf σ' where
  mem := hmem
  lock := hlock
  pc := fun t => by rw [hcl]; exact hpc _ (h.pc t)
  item_uniq := by rw [hcl]; exact h.item_uniq

/-! ### Lock discipline under SMO steps -/

@[simp] theorem held_update (σ : State C K V) (e : ℕ) (s : SPc C) (e' : ℕ) :
    (Function.update σ.smos e s e').held = if e' = e then s.held else (σ.smos e').held := by
  by_cases h : e' = e
  · subst h; simp
  · simp [h]

@[simp] theorem lockedBlocks_update (σ : State C K V) (e : ℕ) (s : SPc C) (e' : ℕ) :
    (Function.update σ.smos e s e').lockedBlocks =
      if e' = e then s.lockedBlocks else (σ.smos e').lockedBlocks := by
  by_cases h : e' = e
  · subst h; simp
  · simp [h]

theorem setLocks_leaves_of_not_mem (σ : State C K V) {Ls : Finset ℕ} {L : ℕ} (b : Bool)
    (h : L ∉ Ls) : (σ.setLocks Ls b).leaves L = σ.leaves L := by
  simp [State.setLocks, h]

theorem LockInv.acquire {σ : State C K V} (h : LockInv σ) {e : ℕ} {Ls : Finset ℕ}
    (he : σ.smos e = .idle)
    (hLs : ∀ L ∈ Ls, (σ.leaves L).live = true ∧ (σ.leaves L).lock = false)
    (halloc : ∀ L ∈ Ls, L < σ.nextLeaf) :
    LockInv ((σ.setLocks Ls true).setSPc e (.locking Ls ∅)) where
  node := by
    intro L
    simp only [State.setSPc_leaves, State.setLocks_lock, State.setSPc_smos, held_update]
    by_cases hL : L ∈ Ls
    · simp only [hL, ite_true, true_iff]
      exact ⟨e, by simp [SPc.held, hL]⟩
    · simp only [hL, ite_false]
      rw [h.node L]
      constructor
      · rintro ⟨e', he'⟩
        refine ⟨e', ?_⟩
        by_cases h' : e' = e
        · subst h'; rw [he] at he'; simp [SPc.held] at he'
        · simpa [h'] using he'
      · rintro ⟨e', he'⟩
        by_cases h' : e' = e
        · simp [h', SPc.held, hL] at he'
        · exact ⟨e', by simpa [h'] using he'⟩
  blk := by
    intro L j
    simp only [State.blk_setSPc, State.blk_setLocks, State.setSPc_smos, lockedBlocks_update]
    rw [h.blk L j]
    constructor
    · rintro ⟨e', he'⟩
      refine ⟨e', ?_⟩
      by_cases h' : e' = e
      · subst h'; rw [he] at he'; simp [SPc.lockedBlocks] at he'
      · simpa [h'] using he'
    · rintro ⟨e', he'⟩
      by_cases h' : e' = e
      · simp [h', SPc.lockedBlocks] at he'
      · exact ⟨e', by simpa [h'] using he'⟩
  uniq := by
    intro e₁ e₂ L h₁ h₂
    simp only [State.setSPc_smos, held_update] at h₁ h₂
    have key : ∀ e', e' ≠ e → L ∈ (σ.smos e').held → L ∉ Ls := fun e' hne hh hL => by
      have := (h.node L).2 ⟨e', hh⟩
      simp [(hLs L hL).2] at this
    split_ifs at h₁ h₂ with c₁ c₂ c₂
    · exact c₁.trans c₂.symm
    · exact absurd (by simpa [SPc.held] using h₁) (key e₂ c₂ h₂)
    · exact absurd (by simpa [SPc.held] using h₂) (key e₁ c₁ h₁)
    · exact h.uniq e₁ e₂ L h₁ h₂
  sub := by
    intro e' x hx
    simp only [State.setSPc_smos, lockedBlocks_update, held_update] at hx ⊢
    split_ifs at hx ⊢
    · simp [SPc.lockedBlocks] at hx
    · exact h.sub e' x hx
  held_alloc := by
    intro e' L hL
    simp only [State.setSPc_smos, held_update, State.setSPc_nextLeaf,
      State.setLocks_nextLeaf] at hL ⊢
    split_ifs at hL
    · exact halloc L (by simpa [SPc.held] using hL)
    · exact h.held_alloc e' L hL

theorem LockInv.lockBlk {σ : State C K V} (h : LockInv σ) {e : ℕ} {Ls : Finset ℕ}
    {done : Finset (ℕ × Fin C)} {L : ℕ} {j : Fin C} (he : σ.smos e = .locking Ls done)
    (hL : L ∈ Ls) (hj : (L, j) ∉ done) :
    LockInv ((σ.setBlk L j (σ.blk L j).faaInc).setSPc e (.locking Ls (insert (L, j) done))) := by
  have hheld : L ∈ (σ.smos e).held := by simp [he, SPc.held, hL]
  have hpre : (σ.blk L j).lock = false := by
    by_contra hc
    have := (h.blk_iff_holder hheld j).1 (by simpa using hc)
    simp [he, SPc.lockedBlocks, hj] at this
  rw [Blk.faaInc_of_unlocked hpre]
  have heldEq : ∀ e', (Function.update σ.smos e (.locking Ls (insert (L, j) done)) e').held =
      (σ.smos e').held := fun e' => by
    by_cases h' : e' = e
    · subst h'; simp [he, SPc.held]
    · simp [h']
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro L'; simpa [heldEq] using h.node L'
  · intro L' j'
    simp only [State.blk_setSPc, State.blk_setBlk, State.setSPc_smos, lockedBlocks_update]
    by_cases hc : L' = L ∧ j' = j
    · obtain ⟨rfl, rfl⟩ := hc
      simp only [and_self, ite_true, true_iff]
      exact ⟨e, by simp [SPc.lockedBlocks]⟩
    · simp only [hc, ite_false]
      rw [h.blk L' j']
      have hne : (L', j') ≠ (L, j) := fun heq => hc (by simpa using heq)
      constructor
      · rintro ⟨e', he'⟩
        refine ⟨e', ?_⟩
        by_cases h' : e' = e
        · subst h'; simp only [ite_true, SPc.lockedBlocks]; rw [he] at he'
          exact Finset.mem_insert_of_mem he'
        · simpa [h'] using he'
      · rintro ⟨e', he'⟩
        refine ⟨e', ?_⟩
        by_cases h' : e' = e
        · subst h'
          simp only [ite_true, SPc.lockedBlocks, Finset.mem_insert, hne, false_or] at he'
          rw [he]; exact he'
        · simpa [h'] using he'
  · intro e₁ e₂ L'; simp only [State.setSPc_smos, State.setBlk_smos, heldEq]; exact h.uniq e₁ e₂ L'
  · intro e' x hx
    simp only [State.setSPc_smos, State.setBlk_smos, heldEq, lockedBlocks_update] at hx ⊢
    split_ifs at hx with h'
    · subst h'
      simp only [SPc.lockedBlocks, Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · simpa [he, SPc.held] using hL
      · have := h.sub e' x (by rw [he]; exact hx); exact this
    · exact h.sub e' x hx
  · intro e' L' hL'; simpa [heldEq] using h.held_alloc e' L' (by simpa [heldEq] using hL')

theorem LockInv.unlockBlk {σ : State C K V} (h : LockInv σ) {e : ℕ} {Ls : Finset ℕ}
    {rem : Finset (ℕ × Fin C)} {L : ℕ} {j : Fin C} (he : σ.smos e = .unlocking Ls rem)
    (hj : (L, j) ∈ rem) :
    LockInv ((σ.setBlk L j (σ.blk L j).faaDec).setSPc e (.unlocking Ls (rem.erase (L, j)))) := by
  have hheld : L ∈ (σ.smos e).held := h.sub e _ (by rw [he]; exact hj)
  have hpre : (σ.blk L j).lock = true := (h.blk_iff_holder hheld j).2 (by rw [he]; exact hj)
  rw [Blk.faaDec_of_locked hpre]
  have heldEq : ∀ e', (Function.update σ.smos e (.unlocking Ls (rem.erase (L, j))) e').held =
      (σ.smos e').held := fun e' => by
    by_cases h' : e' = e
    · subst h'; simp [he, SPc.held]
    · simp [h']
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro L'; simpa [heldEq] using h.node L'
  · intro L' j'
    simp only [State.blk_setSPc, State.blk_setBlk, State.setSPc_smos, lockedBlocks_update]
    by_cases hc : L' = L ∧ j' = j
    · obtain ⟨rfl, rfl⟩ := hc
      simp only [and_self, ite_true, Bool.false_eq_true, false_iff, not_exists]
      intro e'
      by_cases h' : e' = e
      · subst h'; simp [SPc.lockedBlocks]
      · simp only [h', ite_false]
        intro hx
        exact h' (h.uniq _ _ _ (h.sub e' _ hx) hheld)
    · simp only [hc, ite_false]
      rw [h.blk L' j']
      have hne : (L', j') ≠ (L, j) := fun heq => hc (by simpa using heq)
      constructor
      · rintro ⟨e', he'⟩
        refine ⟨e', ?_⟩
        by_cases h' : e' = e
        · subst h'; simp only [ite_true, SPc.lockedBlocks]; rw [he] at he'
          exact Finset.mem_erase.2 ⟨hne, he'⟩
        · simpa [h'] using he'
      · rintro ⟨e', he'⟩
        refine ⟨e', ?_⟩
        by_cases h' : e' = e
        · subst h'
          simp only [ite_true, SPc.lockedBlocks, Finset.mem_erase] at he'
          rw [he]; exact he'.2
        · simpa [h'] using he'
  · intro e₁ e₂ L'; simp only [State.setSPc_smos, State.setBlk_smos, heldEq]; exact h.uniq e₁ e₂ L'
  · intro e' x hx
    simp only [State.setSPc_smos, State.setBlk_smos, heldEq, lockedBlocks_update] at hx ⊢
    split_ifs at hx with h'
    · subst h'
      simp only [SPc.lockedBlocks, Finset.mem_erase] at hx
      exact h.sub e' x (by rw [he]; exact hx.2)
    · exact h.sub e' x hx
  · intro e' L' hL'; simpa [heldEq] using h.held_alloc e' L' (by simpa [heldEq] using hL')

theorem LockInv.release {σ : State C K V} (h : LockInv σ) {e : ℕ} {Ls : Finset ℕ}
    (he : σ.smos e = .unlocking Ls ∅) :
    LockInv ((σ.setLocks Ls false).setSPc e .idle) where
  node := by
    intro L
    simp only [State.setSPc_leaves, State.setLocks_lock, State.setSPc_smos, held_update]
    by_cases hL : L ∈ Ls
    · simp only [hL, ite_true, Bool.false_eq_true, false_iff, not_exists]
      intro e'
      by_cases h' : e' = e
      · simp [h', SPc.held]
      · simp only [h', ite_false]
        intro hx
        exact h' (h.uniq _ _ _ hx (by simp [he, SPc.held, hL]))
    · simp only [hL, ite_false]
      rw [h.node L]
      constructor
      · rintro ⟨e', he'⟩
        refine ⟨e', ?_⟩
        by_cases h' : e' = e
        · subst h'; rw [he] at he'; exact absurd (by simpa [SPc.held] using he') hL
        · simpa [h'] using he'
      · rintro ⟨e', he'⟩
        by_cases h' : e' = e
        · simp [h', SPc.held] at he'
        · exact ⟨e', by simpa [h'] using he'⟩
  blk := by
    intro L j
    simp only [State.blk_setSPc, State.blk_setLocks, State.setSPc_smos, lockedBlocks_update]
    rw [h.blk L j]
    constructor
    · rintro ⟨e', he'⟩
      refine ⟨e', ?_⟩
      by_cases h' : e' = e
      · subst h'; rw [he] at he'; simp [SPc.lockedBlocks] at he'
      · simpa [h'] using he'
    · rintro ⟨e', he'⟩
      by_cases h' : e' = e
      · simp [h', SPc.lockedBlocks] at he'
      · exact ⟨e', by simpa [h'] using he'⟩
  uniq := by
    intro e₁ e₂ L h₁ h₂
    simp only [State.setSPc_smos, held_update] at h₁ h₂
    split_ifs at h₁ h₂ with c₁ c₂ c₂
    · exact c₁.trans c₂.symm
    · simp [SPc.held] at h₁
    · simp [SPc.held] at h₂
    · exact h.uniq e₁ e₂ L h₁ h₂
  sub := by
    intro e' x hx
    simp only [State.setSPc_smos, lockedBlocks_update, held_update] at hx ⊢
    split_ifs at hx ⊢
    · simp [SPc.lockedBlocks] at hx
    · exact h.sub e' x hx
  held_alloc := by
    intro e' L hL
    simp only [State.setSPc_smos, held_update, State.setSPc_nextLeaf,
      State.setLocks_nextLeaf] at hL ⊢
    split_ifs at hL
    · simp [SPc.held] at hL
    · exact h.held_alloc e' L hL

/-! ### Restructuring preserves the invariant -/

section Restructure

variable {σ σ' : State C K V} {e : ℕ} {Ls N : Finset ℕ}

theorem Restructure.blk_frame (R : Restructure σ σ' e Ls N) {L : ℕ} (h₁ : L ∉ Ls) (h₂ : L ∉ N)
    (j : Fin C) : σ'.blk L j = σ.blk L j := by
  simp [State.blk, R.frame L h₁ h₂]

theorem Restructure.target_frame (R : Restructure σ σ' e Ls N) {L : ℕ} (h₁ : L ∉ Ls)
    (h₂ : L ∉ N) (k : K) : Target σ' L k ↔ Target σ L k := by
  simp [Target, R.frame L h₁ h₂]

theorem Restructure.held (R : Restructure σ σ' e Ls N) (e' : ℕ) :
    (σ'.smos e').held = if e' = e then Ls ∪ N else (σ.smos e').held := by
  rw [R.smos, held_update]; rfl

theorem Restructure.lockedBlocks (R : Restructure σ σ' e Ls N) (e' : ℕ) :
    (σ'.smos e').lockedBlocks =
      if e' = e then allBlocks (Ls ∪ N) else (σ.smos e').lockedBlocks := by
  rw [R.smos, lockedBlocks_update]; rfl

theorem Restructure.unpub (R : Restructure σ σ' e Ls N) {p : ℕ} (hu : Unpub σ p) :
    Unpub σ' p := by
  intro L j hf
  by_cases hJ : L ∈ Ls ∪ N
  · obtain ⟨L₀, -, j₀, hf₀, hp₀, -⟩ := R.moved L hJ j hf
    rw [← hp₀]; exact hu L₀ j₀ hf₀
  · rw [Finset.mem_union, not_or] at hJ
    rw [R.blk_frame hJ.1 hJ.2] at hf ⊢; exact hu L j hf

theorem Inv.restructure {done : Finset (ℕ × Fin C)} (h : Inv fpOf σ)
    (he : σ.smos e = .locking Ls done) (R : Restructure σ σ' e Ls N) : Inv fpOf σ' := by
  have hLs : ∀ L ∈ Ls, L < σ.nextLeaf := fun L hL =>
    h.lock.held_alloc e L (by simp [he, SPc.held, hL])
  have hN : ∀ L ∈ N, σ.nextLeaf ≤ L := fun L hL => (R.new_range L hL).1
  have hNLs : ∀ L ∈ N, L ∉ Ls := fun L hL hL' => absurd (hN L hL) (Nat.not_le.2 (hLs L hL'))
  have hm := h.mem
  have mem' : MemInv fpOf σ' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro L j
      by_cases hJ : L ∈ Ls ∪ N
      · cases hf : (σ'.blk L j).free
        · obtain ⟨L₀, -, j₀, -, hp₀, -⟩ := R.moved L hJ j hf
          rw [← hp₀]; exact lt_of_lt_of_le (hm.ptr_lt L₀ j₀) R.next_le
        · exact (R.fresh L hJ j hf).2
      · rw [Finset.mem_union, not_or] at hJ
        rw [R.blk_frame hJ.1 hJ.2]; exact lt_of_lt_of_le (hm.ptr_lt L j) R.next_le
    · intro p hp; rw [R.items]; exact hm.items_fresh p (le_trans R.next_le hp)
    · intro L j hf
      by_cases hJ : L ∈ Ls ∪ N
      · obtain ⟨L₀, -, j₀, hf₀, hp₀, hfp₀⟩ := R.moved L hJ j hf
        obtain ⟨k, v, hkv, hfp, -⟩ := hm.occ L₀ j₀ hf₀
        have hpl := R.placed L hJ j hf
        refine ⟨k, v, by rw [R.items, ← hp₀]; exact hkv, by rw [← hfp₀]; exact hfp, hpl.1,
          hpl.2 k v (by rw [← hp₀]; exact hkv)⟩
      · rw [Finset.mem_union, not_or] at hJ
        rw [R.blk_frame hJ.1 hJ.2] at hf ⊢
        obtain ⟨k, v, hkv, hfp, hT⟩ := hm.occ L j hf
        exact ⟨k, v, by rw [R.items]; exact hkv, hfp, (R.target_frame hJ.1 hJ.2 k).2 hT⟩
    · intro L j hf
      rw [R.items]
      by_cases hJ : L ∈ Ls ∪ N
      · exact hm.items_fresh _ (R.fresh L hJ j hf).1
      · rw [Finset.mem_union, not_or] at hJ
        rw [R.blk_frame hJ.1 hJ.2] at hf ⊢; exact hm.free_tag L j hf
    · intro L₁ j₁ L₂ j₂ hf₁ hf₂ hp
      by_cases h₁ : L₁ ∈ Ls ∪ N <;> by_cases h₂ : L₂ ∈ Ls ∪ N
      · exact R.inj L₁ h₁ j₁ L₂ h₂ j₂ hf₁ hf₂ hp
      · obtain ⟨L₀, hL₀, j₀, hf₀, hp₀, -⟩ := R.moved L₁ h₁ j₁ hf₁
        rw [Finset.mem_union, not_or] at h₂
        rw [R.blk_frame h₂.1 h₂.2] at hf₂ hp
        have := hm.inj L₀ j₀ L₂ j₂ hf₀ hf₂ (hp₀.trans hp)
        exact absurd (this.1 ▸ hL₀) h₂.1
      · obtain ⟨L₀, hL₀, j₀, hf₀, hp₀, -⟩ := R.moved L₂ h₂ j₂ hf₂
        rw [Finset.mem_union, not_or] at h₁
        rw [R.blk_frame h₁.1 h₁.2] at hf₁ hp
        have := hm.inj L₁ j₁ L₀ j₀ hf₁ hf₀ (hp.trans hp₀.symm)
        exact absurd (this.1 ▸ hL₀) h₁.1
      · rw [Finset.mem_union, not_or] at h₁ h₂
        rw [R.blk_frame h₁.1 h₁.2] at hf₁ hp
        rw [R.blk_frame h₂.1 h₂.2] at hf₂ hp
        exact hm.inj L₁ j₁ L₂ j₂ hf₁ hf₂ hp
    · intro L L' k hT hT'
      by_cases h₁ : L ∈ Ls ∪ N <;> by_cases h₂ : L' ∈ Ls ∪ N
      · exact R.disjoint L h₁ L' h₂ k hT.1 hT'.1 hT.2 hT'.2
      · obtain ⟨L₀, hL₀, hT₀⟩ := (R.cover k).2 ⟨L, h₁, hT⟩
        rw [Finset.mem_union, not_or] at h₂
        have := hm.disjoint L₀ L' k hT₀ ((R.target_frame h₂.1 h₂.2 k).1 hT')
        exact absurd (this ▸ hL₀) h₂.1
      · obtain ⟨L₀, hL₀, hT₀⟩ := (R.cover k).2 ⟨L', h₂, hT'⟩
        rw [Finset.mem_union, not_or] at h₁
        have := hm.disjoint L₀ L k hT₀ ((R.target_frame h₁.1 h₁.2 k).1 hT)
        exact absurd (this ▸ hL₀) h₁.1
      · rw [Finset.mem_union, not_or] at h₁ h₂
        exact hm.disjoint L L' k ((R.target_frame h₁.1 h₁.2 k).1 hT)
          ((R.target_frame h₂.1 h₂.2 k).1 hT')
    · intro k
      obtain ⟨L, hL⟩ := hm.cover k
      by_cases hL' : L ∈ Ls
      · obtain ⟨L', -, hT'⟩ := (R.cover k).1 ⟨L, hL', hL⟩
        exact ⟨L', hT'⟩
      · have hLN : L ∉ N := fun hn => by
          have := (hm.unalloc L (hN L hn)).1
          simp [Target, this] at hL
        exact ⟨L, (R.target_frame hL' hLN k).2 hL⟩
    · intro L hL
      have hLN : L ∉ N := fun hn => absurd hL (Nat.not_le.2 (R.new_range L hn).2)
      have hLLs : L ∉ Ls := fun hl => absurd (lt_of_lt_of_le (hLs L hl) R.nextLeaf_le)
        (Nat.not_lt.2 hL)
      have := hm.unalloc L (le_trans R.nextLeaf_le hL)
      simpa [State.blk, R.frame L hLLs hLN] using this
  have lock' : LockInv σ' := by
    have hl := h.lock
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro L
      by_cases hJ : L ∈ Ls ∪ N
      · simp only [(R.locked L hJ).1, true_iff]
        exact ⟨e, by simp [R.held, hJ]⟩
      · rw [Finset.mem_union, not_or] at hJ
        rw [R.frame L hJ.1 hJ.2, hl.node L]
        constructor
        · rintro ⟨e', he'⟩
          refine ⟨e', ?_⟩
          rw [R.held]
          split_ifs with h'
          · subst h'; rw [he] at he'; exact absurd he' (by simpa [SPc.held] using hJ.1)
          · exact he'
        · rintro ⟨e', he'⟩
          rw [R.held] at he'
          split_ifs at he' with h'
          · simp [hJ.1, hJ.2] at he'
          · exact ⟨e', he'⟩
    · intro L j
      by_cases hJ : L ∈ Ls ∪ N
      · simp only [(R.locked L hJ).2 j, true_iff]
        exact ⟨e, by simp [R.lockedBlocks, hJ]⟩
      · rw [Finset.mem_union, not_or] at hJ
        rw [R.blk_frame hJ.1 hJ.2, hl.blk L j]
        constructor
        · rintro ⟨e', he'⟩
          refine ⟨e', ?_⟩
          rw [R.lockedBlocks]
          split_ifs with h'
          · subst h'
            have := hl.sub e' _ he'
            rw [he] at this; exact absurd (by simpa [SPc.held] using this) hJ.1
          · exact he'
        · rintro ⟨e', he'⟩
          rw [R.lockedBlocks] at he'
          split_ifs at he' with h'
          · simp [hJ.1, hJ.2] at he'
          · exact ⟨e', he'⟩
    · intro e₁ e₂ L h₁ h₂
      rw [R.held] at h₁ h₂
      have key : ∀ e', e' ≠ e → L ∈ (σ.smos e').held → L ∉ Ls ∪ N := fun e' hne hh hJ => by
        rcases Finset.mem_union.1 hJ with hJ | hJ
        · exact hne (hl.uniq _ _ _ hh (by simp [he, SPc.held, hJ]))
        · exact absurd (hl.held_alloc e' L hh) (Nat.not_lt.2 (hN L hJ))
      split_ifs at h₁ h₂ with c₁ c₂ c₂
      · exact c₁.trans c₂.symm
      · exact absurd h₁ (key e₂ c₂ h₂)
      · exact absurd h₂ (key e₁ c₁ h₁)
      · exact hl.uniq e₁ e₂ L h₁ h₂
    · intro e' x hx
      rw [R.lockedBlocks] at hx; rw [R.held]
      split_ifs at hx ⊢
      · obtain ⟨L, j⟩ := x; simpa using hx
      · exact hl.sub e' x hx
    · intro e' L hL
      rw [R.held] at hL
      split_ifs at hL
      · rcases Finset.mem_union.1 hL with hL | hL
        · exact lt_of_lt_of_le (hLs L hL) R.nextLeaf_le
        · exact (R.new_range L hL).2
      · exact lt_of_lt_of_le (hl.held_alloc e' L hL) R.nextLeaf_le
  refine Inv.of_smo h R.clients mem' lock' ?_
  intro pc hpc
  cases pc with
  | ready op q =>
    cases q with
    | none => simp [PcInv]
    | some p' => exact ⟨by simpa [R.items] using hpc.1, R.unpub hpc.2⟩
  | insCas k v p' L j w =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hpc
    refine ⟨by rw [R.items]; exact h1, R.unpub h2, h3, h4, lt_of_lt_of_le h5 R.next_le, ?_⟩
    intro heq
    by_cases hJ : L ∈ Ls ∪ N
    · exfalso
      cases hf : (σ'.blk L j).free
      · have := congrArg Blk.free heq; simp [hf, h3] at this
      · have hfr := (R.fresh L hJ j hf).1
        have := congrArg Blk.ptr heq; simp only [Blk.unl_ptr] at this; omega
    · rw [Finset.mem_union, not_or] at hJ
      rw [R.blk_frame hJ.1 hJ.2] at heq
      exact (R.target_frame hJ.1 hJ.2 k).2 (h6 heq)
  | updCas k v p' L j w =>
    obtain ⟨h1, h2, h3⟩ := hpc
    exact ⟨by rw [R.items]; exact h1, R.unpub h2, by simpa [R.items] using h3⟩
  | delCas k L j w => simpa [PcInv, R.items] using hpc
  | idle => simp [PcInv]
  | dedup => simp [PcInv]
  | dedupCas => simpa [PcInv] using hpc
  | ret => simp [PcInv]

end Restructure

/-! ### The induction -/

theorem MemInv.setPc {σ : State C K V} (h : MemInv fpOf σ) (t pc) : MemInv fpOf (σ.setPc t pc) :=
  h.of_unl (by simp) (by simp) (by simp) rfl rfl rfl (by simp)

theorem LockInv.setPc {σ : State C K V} (h : LockInv σ) (t pc) : LockInv (σ.setPc t pc) :=
  ⟨by simpa using h.node, by simpa using h.blk, by simpa using h.uniq, by simpa using h.sub,
    by simpa using h.held_alloc⟩

theorem PcInv.setPc {σ : State C K V} {pc : Pc C K V} (h : PcInv σ pc) (t q) :
    PcInv (σ.setPc t q) pc :=
  (PcInv_congr pc (by simp) (by simp) (by simp) rfl rfl).2 h

theorem PcInv.item_some {σ : State C K V} {pc : Pc C K V} (h : PcInv σ pc) {p : ℕ}
    (hp : pc.item? = some p) : ∃ x, σ.items p = some x := by
  cases pc with
  | ready op q =>
    cases q with
    | none => cases hp
    | some p' => cases hp; obtain ⟨⟨k, v, -, h⟩, -⟩ := h; exact ⟨_, h⟩
  | insCas => cases hp; exact ⟨_, h.1⟩
  | updCas => cases hp; exact ⟨_, h.1⟩
  | _ => cases hp

theorem init_blk (L : ℕ) (j : Fin C) : (init : State C K V).blk L j = Blk.freed 0 := by
  unfold init State.blk; dsimp only; split <;> rfl

theorem init_live (L : ℕ) : ((init : State C K V).leaves L).live = decide (L = 0) := by
  unfold init; by_cases h : L = 0 <;> simp [h, rootLeaf, deadLeaf]

theorem Inv.init : Inv fpOf (init : State C K V) where
  mem := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro L j; rw [init_blk]; change 0 < 1; omega
    · intro p _; rfl
    · intro L j hf; simp [init_blk] at hf
    · intro L j _; rfl
    · intro L j _ _ hf; simp [init_blk] at hf
    · intro L L' k hT hT'
      have h1 := hT.1; have h2 := hT'.1
      simp only [init_live, decide_eq_true_eq] at h1 h2
      omega
    · intro k
      refine ⟨0, by simp [init_live], ?_⟩
      simp [Sys.init, rootLeaf]
    · intro L hL
      have : L ≠ 0 := by simp [Sys.init] at hL; omega
      refine ⟨by simp [init_live, this], by simp [Sys.init, this, deadLeaf], fun j => ?_⟩
      simp [init_blk]
  lock := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro L
      unfold Sys.init; by_cases h : L = 0 <;> simp [h, rootLeaf, deadLeaf, SPc.held]
    · intro L j; rw [init_blk]; simp [Sys.init, SPc.lockedBlocks]
    · intro e e' L h; simp [Sys.init, SPc.held] at h
    · intro e x h; simp [Sys.init, SPc.lockedBlocks] at h
    · intro e L h; simp [Sys.init, SPc.held] at h
  pc := fun t => by simp [Sys.init, PcInv]
  item_uniq := fun t t' p _ h => by simp [Sys.init, Pc.item?] at h

theorem findHit_spec {σ : State C K V} {L : ℕ} {k : K} {j : Fin C}
    (h : findHit fpOf σ L k = some j) : IsHit fpOf σ L k j := by
  unfold findHit at h
  split_ifs at h with hex
  cases h; exact Fin.find_spec hex

theorem firstFree_spec {σ : State C K V} {L : ℕ} {j : Fin C} (h : firstFree σ L = some j) :
    (σ.blk L j).free = true := by
  unfold firstFree at h
  split_ifs at h with hex
  cases h; exact Fin.find_spec hex

/-- **Preservation.** Every step of every client and SMO entity preserves the invariant. -/
theorem Inv.step {σ σ' : State C K V} {l : Option (Lbl K V)} (h : Inv fpOf σ)
    (hs : Step fpOf σ l σ') : Inv fpOf σ' := by
  cases hs with
  | invoke t op hc => exact h.setPc t _ (by simp [PcInv]) (Or.inl rfl)
  | alloc t op k v hc hop =>
    refine Inv.of_update h t (.ready op (some σ.next)) (by simp) ?_
      ((h.mem.allocItem (k, v)).setPc _ _) ?_ ?_ ?_
    · rintro p hp t' ht' hp'
      cases hp
      obtain ⟨x, hx⟩ := (h.pc t').item_some hp'
      exact absurd (h.mem.lt_of_items hx) (lt_irrefl _)
    · exact ⟨by simpa using h.lock.node, by simpa using h.lock.blk, by simpa using h.lock.uniq,
        by simpa using h.lock.sub, by simpa using h.lock.held_alloc⟩
    · intro t' _; exact (PcInv_allocItem h.mem (h.pc t') _).setPc _ _
    · refine ⟨⟨k, v, hop, by simp⟩, fun L j _ => ?_⟩
      simpa using (h.mem.ptr_lt L j).ne
  | read t k L hc hT => exact h.setPc t _ (by simp [PcInv]) (Or.inl rfl)
  | insFound t k v p L j hc => exact h.setPc t _ (by simp [PcInv]) (Or.inl rfl)
  | insTry t k v p L j hc hT hlock _ hff =>
    have hp := h.pc t; rw [hc] at hp
    obtain ⟨⟨k', v', hop, hkv⟩, hu⟩ := hp
    have hk : k' = k ∧ v' = v := by
      rcases hop with hop | hop <;> cases hop; exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := hk
    refine h.setPc t _ ⟨hkv, hu, firstFree_spec hff, h.lock.blk_unlocked hlock j,
      h.mem.ptr_lt L j, fun _ => hT⟩ (Or.inr (by rw [hc]; rfl))
  | insCasOk t k v p L j w hc hb =>
    have hp := h.pc t; rw [hc] at hp
    obtain ⟨h1, h2, h3, h4, -, h6⟩ := hp
    have hT : Target σ L k := h6 (by rw [hb]; cases w; simp_all [Blk.unl])
    refine Inv.of_update h t (.dedup k v L) (by simp) (by simp [Pc.item?])
      ((h.mem.setOcc hT h1 h2).setPc _ _)
      ((h.lock.setBlk_same (by simp [hb, h4])).setPc _ _) ?_ (by simp [PcInv])
    intro t' ht'
    refine (PcInv_setOcc (h.pc t') ?_).setPc _ _
    intro p' hp' hpp
    subst hpp
    exact h.item_uniq t t' p (Ne.symm ht') (by rw [hc]; rfl) hp'
  | insCasFail t k v p L j w hc _ =>
    have hp := h.pc t; rw [hc] at hp
    exact h.setPc t _ ⟨⟨k, v, Or.inl rfl, hp.1⟩, hp.2.1⟩ (Or.inr (by rw [hc]; rfl))
  | dedupFound t k v L i j hc _ _ _ hlk => exact h.setPc t _ hlk (Or.inl rfl)
  | dedupDone t k v L hc _ => exact h.setPc t _ (by simp [PcInv]) (Or.inl rfl)
  | dedupCas t k v L j w hc =>
    have hp := h.pc t; rw [hc] at hp
    split_ifs with hb
    · refine Inv.of_update h t (.dedup k v L) (by simp) (by simp [Pc.item?])
        ((h.mem.setFreed L j).setPc _ _)
        (((h.lock.setBlk_same (by rw [hb]; exact hp.symm)).bump).setPc _ _) ?_
        (by simp [PcInv])
      intro t' _; exact (PcInv_setFreed (h.pc t') L j).setPc _ _
    · exact h.setPc t _ (by simp [PcInv]) (Or.inl rfl)
  | delFound t k L j hc hT hlock hf =>
    obtain ⟨hfr, -, hkey⟩ := findHit_spec hf
    obtain ⟨x, hx, hxk⟩ := Option.map_eq_some_iff.1 hkey
    obtain ⟨k', v⟩ := x
    simp only at hxk; subst hxk
    exact h.setPc t _ ⟨h.lock.blk_unlocked hlock j, hfr, v, hx⟩ (Or.inl rfl)
  | delAbsent t k L hc => exact h.setPc t _ (by simp [PcInv]) (Or.inl rfl)
  | delCasOk t k L j w hc hb =>
    have hp := h.pc t; rw [hc] at hp
    refine Inv.of_update h t (.ret (.delete k) (.done true)) (by simp) (by simp [Pc.item?])
      ((h.mem.setFreed L j).setPc _ _)
      (((h.lock.setBlk_same (by simp [hb, hp.1])).bump).setPc _ _) ?_ (by simp [PcInv])
    intro t' _; exact (PcInv_setFreed (h.pc t') L j).setPc _ _
  | delCasFail t k L j w hc _ => exact h.setPc t _ (by simp [PcInv]) (Or.inl rfl)
  | updFound t k v p L j hc hT hlock hf =>
    have hp := h.pc t; rw [hc] at hp
    obtain ⟨⟨k', v', hop, hkv⟩, hu⟩ := hp
    have hk : k' = k ∧ v' = v := by
      rcases hop with hop | hop <;> cases hop; exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := hk
    obtain ⟨hfr, -, hkey⟩ := findHit_spec hf
    obtain ⟨x, hx, hxk⟩ := Option.map_eq_some_iff.1 hkey
    obtain ⟨k'', v₀⟩ := x
    simp only at hxk; subst hxk
    exact h.setPc t _ ⟨hkv, hu, h.lock.blk_unlocked hlock j, hfr, v₀, hx⟩
      (Or.inr (by rw [hc]; rfl))
  | updAbsent t k v p L hc => exact h.setPc t _ (by simp [PcInv]) (Or.inl rfl)
  | updCasOk t k v p L j w hc hb =>
    have hp := h.pc t; rw [hc] at hp
    obtain ⟨h1, h2, h3, h4, v₀, h5⟩ := hp
    obtain ⟨k', v', hkv, -, hT⟩ := h.mem.occ L j (by rw [hb]; exact h4)
    rw [hb, h5] at hkv
    cases hkv
    refine Inv.of_update h t (.ret (.update k v) (.done true)) (by simp) (by simp [Pc.item?])
      ((h.mem.setOcc hT h1 h2).setPc _ _)
      ((h.lock.setBlk_same (by simp [hb, h3])).setPc _ _) ?_ (by simp [PcInv])
    intro t' ht'
    refine (PcInv_setOcc (h.pc t') ?_).setPc _ _
    intro p' hp' hpp
    subst hpp
    exact h.item_uniq t t' p (Ne.symm ht') (by rw [hc]; rfl) hp'
  | updCasFail t k v p L j w hc _ =>
    have hp := h.pc t; rw [hc] at hp
    exact h.setPc t _ ⟨⟨k, v, Or.inr rfl, hp.1⟩, hp.2.1⟩ (Or.inr (by rw [hc]; rfl))
  | respond t op r hc => exact h.setPc t _ (by simp [PcInv]) (Or.inl rfl)
  | smoAcquire e Ls he hne hLs =>
    have halloc : ∀ L ∈ Ls, L < σ.nextLeaf := fun L hL => h.mem.lt_nextLeaf (hLs L hL).1
    refine Inv.of_smo h (by simp) ?_ (h.lock.acquire he hLs halloc) ?_
    · refine h.mem.of_unl (by simp) (by simp) (by simp) rfl rfl rfl ?_
      intro L hL
      have : L ∉ Ls := fun h' => absurd (halloc L h') (Nat.not_lt.2 hL)
      simp [setLocks_leaves_of_not_mem _ _ this]
    · intro pc hpc
      exact (PcInv_congr (σ := σ) pc (by simp) (by simp) (by simp) (by simp) (by simp)).2 hpc
  | smoLock e Ls done L j he hL hj =>
    have hheld : L ∈ (σ.smos e).held := by simp [he, SPc.held, hL]
    have hpre : (σ.blk L j).lock = false := by
      by_contra hc
      have := (h.lock.blk_iff_holder hheld j).1 (by simpa using hc)
      simp [he, SPc.lockedBlocks, hj] at this
    have hunl : ∀ L' j', (((σ.setBlk L j (σ.blk L j).faaInc).setSPc e
        (.locking Ls (insert (L, j) done))).blk L' j').unl = (σ.blk L' j').unl := by
      intro L' j'
      simp only [State.blk_setSPc, State.blk_setBlk]
      split_ifs with hc
      · obtain ⟨rfl, rfl⟩ := hc; rw [Blk.faaInc_of_unlocked hpre]; rfl
      · rfl
    have hlt := h.lock.held_alloc e L hheld
    refine Inv.of_smo h (by simp) ?_ (h.lock.lockBlk he hL hj) ?_
    · refine h.mem.of_unl hunl (by simp) (by simp) rfl rfl rfl ?_
      intro L' hL'
      have : L' ≠ L := by omega
      simp [State.setBlk, this]
    · intro pc hpc
      exact (PcInv_congr (σ := σ) pc hunl (by simp) (by simp) (by simp) (by simp)).2 hpc
  | smoRestructure _ e Ls N done he _ R => exact h.restructure he R
  | smoUnlock e Ls rem L j he hj =>
    have hheld : L ∈ (σ.smos e).held := h.lock.sub e _ (by rw [he]; exact hj)
    have hpre : (σ.blk L j).lock = true :=
      (h.lock.blk_iff_holder hheld j).2 (by rw [he]; exact hj)
    have hunl : ∀ L' j', (((σ.setBlk L j (σ.blk L j).faaDec).setSPc e
        (.unlocking Ls (rem.erase (L, j)))).blk L' j').unl = (σ.blk L' j').unl := by
      intro L' j'
      simp only [State.blk_setSPc, State.blk_setBlk]
      split_ifs with hc
      · obtain ⟨rfl, rfl⟩ := hc; rw [Blk.faaDec_of_locked hpre]; rfl
      · rfl
    have hlt := h.lock.held_alloc e L hheld
    refine Inv.of_smo h (by simp) ?_ (h.lock.unlockBlk he hj) ?_
    · refine h.mem.of_unl hunl (by simp) (by simp) rfl rfl rfl ?_
      intro L' hL'
      have : L' ≠ L := by omega
      simp [State.setBlk, this]
    · intro pc hpc
      exact (PcInv_congr (σ := σ) pc hunl (by simp) (by simp) (by simp) (by simp)).2 hpc
  | smoRelease e Ls he =>
    refine Inv.of_smo h (by simp) ?_ (h.lock.release he) ?_
    · refine h.mem.of_unl (by simp) (by simp) (by simp) rfl rfl rfl ?_
      intro L hL
      have : L ∉ Ls := fun h' =>
        absurd (h.lock.held_alloc e L (by simp [he, SPc.held, h'])) (Nat.not_lt.2 hL)
      simp [setLocks_leaves_of_not_mem _ _ this]
    · intro pc hpc
      exact (PcInv_congr (σ := σ) pc (by simp) (by simp) (by simp) (by simp) (by simp)).2 hpc

/-- **Safety.** The invariant holds in every state of every execution. -/
theorem Inv.reach {P : State C K V → Prop} {σ : State C K V} {tr : List (Lbl K V)}
    (h : Reach fpOf P σ tr) : Inv fpOf σ := by
  induction h with
  | init => exact Inv.init
  | step _ hs _ ih => exact ih.step hs

/-! ### SMO isolation -/

/-- **A fully locked leaf is frozen (§3.3, §4.2).** While SMO entity `e` holds the node lock
of `L` and has FAA-locked every block of `L`, no step by any other thread changes `L`:
* client CASes fail, because they expect an unlocked block;
* other SMO entities cannot touch a leaf they do not hold.

So the entity's read–move–write sequence has the same effect as the single
`smoRestructure` step used in the model. -/
theorem locked_leaf_frozen {σ σ' : State C K V} {l : Option (Lbl K V)} (h : Inv fpOf σ)
    {e : ℕ} {Ls : Finset ℕ} {done : Finset (ℕ × Fin C)} {L : ℕ}
    (he : σ.smos e = .locking Ls done) (hall : allBlocks Ls ⊆ done) (hL : L ∈ Ls)
    (hs : Step fpOf σ l σ') (hother : σ'.smos e = σ.smos e) : σ'.leaves L = σ.leaves L := by
  have hheld : L ∈ (σ.smos e).held := by simp [he, SPc.held, hL]
  have hlocked : ∀ j, (σ.blk L j).lock = true := fun j =>
    (h.lock.blk_iff_holder hheld j).2 (by rw [he]; exact hall (by simp [hL]))
  have hhdr : (σ.leaves L).lock = true := (h.lock.node L).2 ⟨e, hheld⟩
  -- a client CAS that succeeds never targets `L`
  have cas : ∀ {L' : ℕ} {j : Fin C} {w b : Blk}, σ.blk L' j = w → w.lock = false →
      (σ.setBlk L' j b).leaves L = σ.leaves L := by
    intro L' j w b hb hw
    have : L' ≠ L := by
      rintro rfl
      have := hlocked j
      rw [hb, hw] at this
      cases this
    simp [State.setBlk, Ne.symm this]
  cases hs with
  | insCasOk t k v p L' j w hc hb =>
    have hp := h.pc t; rw [hc] at hp; simpa using cas hb hp.2.2.2.1
  | dedupCas t k v L' j w hc =>
    have hp := h.pc t; rw [hc] at hp
    split_ifs with hb
    · simpa using cas hb hp
    · simp
  | delCasOk t k L' j w hc hb =>
    have hp := h.pc t; rw [hc] at hp; simpa using cas hb hp.1
  | updCasOk t k v p L' j w hc hb =>
    have hp := h.pc t; rw [hc] at hp; simpa using cas hb hp.2.2.1
  | smoAcquire e' Ls' _ _ hLs' =>
    have : L ∉ Ls' := fun h' => by simp [(hLs' L h').2] at hhdr
    simp [setLocks_leaves_of_not_mem _ _ this]
  | smoLock e' Ls' done' L' j he' hL' hj =>
    have : L' ≠ L := by
      rintro rfl
      have := h.lock.uniq e e' L' hheld (by simp [he', SPc.held, hL'])
      subst this
      rw [he] at he'; cases he'
      exact hj (hall (by simp [hL]))
    simp [State.setBlk, Ne.symm this]
  | smoRestructure σ'' e' Ls' N' done' he' _ R =>
    have hne : e' ≠ e := by
      rintro rfl; rw [R.smos] at hother; simp [he] at hother
    have h1 : L ∉ Ls' := fun h' =>
      hne (h.lock.uniq e' e L (by simp [he', SPc.held, h']) hheld)
    have h2 : L ∉ N' := fun h' =>
      absurd (h.lock.held_alloc e L hheld) (Nat.not_lt.2 (R.new_range L h').1)
    exact R.frame L h1 h2
  | smoUnlock e' Ls' rem L' j he' hj =>
    have : L' ≠ L := by
      rintro rfl
      have := h.lock.uniq e e' L' hheld (h.lock.sub e' _ (by rw [he']; exact hj))
      subst this; rw [he] at he'; cases he'
    simp [State.setBlk, Ne.symm this]
  | smoRelease e' Ls' he' =>
    have : L ∉ Ls' := fun h' => by
      have := h.lock.uniq e e' L hheld (by simp [he', SPc.held, h'])
      subst this; rw [he] at he'; cases he'
    simp [setLocks_leaves_of_not_mem _ _ this]
  | _ => simp

end Faunus.Sys

end
