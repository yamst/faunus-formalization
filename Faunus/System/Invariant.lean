module

public import Faunus.System.Step

/-!
# The safety invariant

`Inv fpOf σ` holds in every reachable state (`Faunus.Sys.Inv.reach`), whatever the number of
clients and SMO entities and whatever the interleaving. It has four parts:

* `MemInv`: well-formedness of MS memory. Occupied blocks point to KV-items with the right
  fingerprint, in a live leaf whose fences cover the key (§3.1). Live leaves partition the
  key space. Free blocks carry refill tags that are never item pointers. No item pointer is
  stored twice. Unallocated leaf slots are empty.
* `LockInv`: **every lock bit in memory is held by an SMO entity** (§3.3, §4.4). A node lock
  is set iff exactly one SMO entity holds that leaf; a block's lock bit is set iff the SMO
  entity holding its leaf has FAA-locked it and not yet unlocked it. Clients never hold a
  lock, so a client crash cannot block or corrupt anything: this is the paper's
  "IDU lock-free" property.
* `PcInv`: what each client knows about the block it is about to CAS.
* `item_uniq`: no two clients hold the same freshly allocated KV-item.

The invariant is parameterized by the fingerprint function `fpOf`.
-/

@[expose] public section

namespace Faunus.Sys

open Faunus.Spec

variable {C : ℕ} {K V : Type} [LinearOrder K] (fpOf : K → Fingerprint)

/-- Pointer `p` is stored in no occupied block. -/
def Unpub (σ : State C K V) (p : ℕ) : Prop :=
  ∀ L j, (σ.blk L j).free = false → (σ.blk L j).ptr ≠ p

/-- Well-formedness of memory. -/
structure MemInv (σ : State C K V) : Prop where
  ptr_lt : ∀ L j, (σ.blk L j).ptr < σ.next
  items_fresh : ∀ p, σ.next ≤ p → σ.items p = none
  occ : ∀ L j, (σ.blk L j).free = false → ∃ k v, σ.items (σ.blk L j).ptr = some (k, v) ∧
    (σ.blk L j).fp = fpOf k ∧ Target σ L k
  free_tag : ∀ L j, (σ.blk L j).free = true → σ.items (σ.blk L j).ptr = none
  inj : ∀ L j L' j', (σ.blk L j).free = false → (σ.blk L' j').free = false →
    (σ.blk L j).ptr = (σ.blk L' j').ptr → L = L' ∧ j = j'
  disjoint : ∀ L L' k, Target σ L k → Target σ L' k → L = L'
  cover : ∀ k, ∃ L, Target σ L k
  unalloc : ∀ L, σ.nextLeaf ≤ L → (σ.leaves L).live = false ∧ (σ.leaves L).lock = false ∧
    ∀ j, (σ.blk L j).free = true ∧ (σ.blk L j).lock = false

/-- Lock discipline: every lock is held by an SMO entity. -/
structure LockInv (σ : State C K V) : Prop where
  node : ∀ L, (σ.leaves L).lock = true ↔ ∃ e, L ∈ (σ.smos e).held
  blk : ∀ L j, (σ.blk L j).lock = true ↔ ∃ e, (L, j) ∈ (σ.smos e).lockedBlocks
  uniq : ∀ e e' L, L ∈ (σ.smos e).held → L ∈ (σ.smos e').held → e = e'
  sub : ∀ e x, x ∈ (σ.smos e).lockedBlocks → x.1 ∈ (σ.smos e).held
  held_alloc : ∀ e L, L ∈ (σ.smos e).held → L < σ.nextLeaf

/-- What a client knows in each program counter. -/
def PcInv (σ : State C K V) : Pc C K V → Prop
  | .ready op (some p) =>
    (∃ k v, (op = .insert k v ∨ op = .update k v) ∧ σ.items p = some (k, v)) ∧ Unpub σ p
  | .insCas k v p L j w =>
    σ.items p = some (k, v) ∧ Unpub σ p ∧ w.free = true ∧ w.lock = false ∧ w.ptr < σ.next ∧
      ((σ.blk L j).unl = w → Target σ L k)
  | .dedupCas _ _ _ _ w => w.lock = false
  | .delCas k _ _ w => w.lock = false ∧ w.free = false ∧ ∃ v, σ.items w.ptr = some (k, v)
  | .updCas k v p _ _ w =>
    σ.items p = some (k, v) ∧ Unpub σ p ∧ w.lock = false ∧ w.free = false ∧
      ∃ v₀, σ.items w.ptr = some (k, v₀)
  | _ => True

/-- The KV-item a client has allocated and not yet published. -/
def Pc.item? {C : ℕ} {K V : Type} : Pc C K V → Option ℕ
  | .ready _ p => p
  | .insCas _ _ p .. => some p
  | .updCas _ _ p .. => some p
  | _ => none

/-- The safety invariant. -/
structure Inv (σ : State C K V) : Prop where
  mem : MemInv fpOf σ
  lock : LockInv σ
  pc : ∀ t, PcInv σ (σ.clients t)
  item_uniq : ∀ t t' p, t ≠ t' → (σ.clients t).item? = some p → (σ.clients t').item? = some p →
    False

/-! ### Basic consequences -/

variable {fpOf}

theorem MemInv.lt_of_items {σ : State C K V} (h : MemInv fpOf σ) {p : ℕ} {x : K × V}
    (hp : σ.items p = some x) : p < σ.next := by
  by_contra hc
  rw [h.items_fresh p (Nat.le_of_not_lt hc)] at hp
  cases hp

theorem MemInv.lt_nextLeaf {σ : State C K V} (h : MemInv fpOf σ) {L : ℕ}
    (hL : (σ.leaves L).live = true) : L < σ.nextLeaf := by
  by_contra hc
  have := (h.unalloc L (Nat.le_of_not_lt hc)).1
  simp_all

/-- A leaf whose node lock is clear has no locked block. -/
theorem LockInv.blk_unlocked {σ : State C K V} (h : LockInv σ) {L : ℕ}
    (hL : (σ.leaves L).lock = false) (j : Fin C) : (σ.blk L j).lock = false := by
  by_contra hc
  obtain ⟨e, he⟩ := (h.blk L j).1 (by simpa using hc)
  have := (h.node L).2 ⟨e, h.sub e _ he⟩
  simp_all

/-- A block in a held leaf is locked iff its holder has it in its locked set. -/
theorem LockInv.blk_iff_holder {σ : State C K V} (h : LockInv σ) {e L : ℕ}
    (he : L ∈ (σ.smos e).held) (j : Fin C) :
    (σ.blk L j).lock = true ↔ (L, j) ∈ (σ.smos e).lockedBlocks := by
  rw [h.blk]
  constructor
  · rintro ⟨e', he'⟩
    have := h.uniq _ _ _ he (h.sub e' _ he')
    subst this; exact he'
  · exact fun hx => ⟨e, hx⟩

/-! ### Congruence: the invariant parts depend only on some fields -/

theorem PcInv_congr {σ σ' : State C K V} (pc : Pc C K V)
    (hblk : ∀ L j, (σ'.blk L j).unl = (σ.blk L j).unl)
    (hlive : ∀ L, (σ'.leaves L).live = (σ.leaves L).live)
    (hfen : ∀ L, (σ'.leaves L).fences = (σ.leaves L).fences)
    (hitems : σ'.items = σ.items) (hnext : σ'.next = σ.next) :
    PcInv σ' pc ↔ PcInv σ pc := by
  have hfree : ∀ L j, (σ'.blk L j).free = (σ.blk L j).free := fun L j => by
    simpa using congrArg Blk.free (hblk L j)
  have hptr : ∀ L j, (σ'.blk L j).ptr = (σ.blk L j).ptr := fun L j => by
    simpa using congrArg Blk.ptr (hblk L j)
  have hun : ∀ p, Unpub σ' p ↔ Unpub σ p := fun p => by
    simp only [Unpub, hfree, hptr]
  have htg : ∀ L k, Target σ' L k ↔ Target σ L k := fun L k => by
    simp only [Target, hlive, hfen]
  cases pc with
  | ready op p => cases p <;> simp [PcInv, hun, hitems]
  | insCas k v p L j w => simp [PcInv, hun, htg, hitems, hnext, hblk]
  | updCas => simp [PcInv, hun, hitems]
  | delCas => simp [PcInv, hitems]
  | _ => simp [PcInv]

theorem Target_setBlk (σ : State C K V) (L j b L' k) :
    Target (σ.setBlk L j b) L' k ↔ Target σ L' k := by
  simp [Target]

theorem Target_setLocks (σ : State C K V) (Ls b L k) :
    Target (σ.setLocks Ls b) L k ↔ Target σ L k := by
  simp [Target]

/-- Steps that change only one client's program counter. -/
theorem Inv.setPc {σ : State C K V} (h : Inv fpOf σ) (t : ℕ) (pc : Pc C K V)
    (hpc : PcInv σ pc) (hitem : pc.item? = none ∨ pc.item? = (σ.clients t).item?) :
    Inv fpOf (σ.setPc t pc) where
  mem := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.mem
    exact ⟨h1, h2, by simpa [Target] using h3, h4, h5, by simpa [Target] using h6,
      by simpa [Target] using h7, h8⟩
  lock := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := h.lock
    exact ⟨h1, h2, h3, h4, h5⟩
  pc := by
    intro t'
    simp only [State.setPc_clients]
    by_cases ht : t' = t
    · subst ht
      simpa using (PcInv_congr (σ' := σ.setPc t' pc) _ (by simp) (by simp) (by simp) rfl rfl).2 hpc
    · rw [Function.update_of_ne ht]
      exact (PcInv_congr _ (by simp) (by simp) (by simp) rfl rfl).2 (h.pc t')
  item_uniq := by
    intro t₁ t₂ p hne h₁ h₂
    simp only [State.setPc_clients] at h₁ h₂
    by_cases e₁ : t₁ = t
    · subst e₁
      rw [Function.update_of_ne (Ne.symm hne)] at h₂
      simp only [Function.update_self] at h₁
      rcases hitem with hn | hs
      · rw [hn] at h₁; cases h₁
      · exact h.item_uniq _ _ p hne (hs ▸ h₁) h₂
    · rw [Function.update_of_ne e₁] at h₁
      by_cases e₂ : t₂ = t
      · subst e₂
        simp only [Function.update_self] at h₂
        rcases hitem with hn | hs
        · rw [hn] at h₂; cases h₂
        · exact h.item_uniq _ _ p hne h₁ (hs ▸ h₂)
      · rw [Function.update_of_ne e₂] at h₂
        exact h.item_uniq _ _ p hne h₁ h₂

end Faunus.Sys

end
