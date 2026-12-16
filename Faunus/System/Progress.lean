module

public import Faunus.System.Safety
public import Mathlib.Logic.Relation
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Progress

**SMO entities are wait-free once active (§3.3, §4.4).**
* `smo_enabled`: from every reachable state, an active SMO entity has a step of its own
  available, whatever the other threads are doing. When all its blocks are locked, the
  `refresh` restructuring (refill the free blocks, move nothing) always satisfies
  `Restructure`. So the specification is never vacuous.
* `smo_rank_lt`: every step that changes an active entity's program counter strictly
  decreases its rank (lexicographic: phase, then remaining blocks). Only steps by the entity
  itself can change it. So an entity that holds `Ls` releases its locks after at most
  `C·|Ls| + 1 + C·|Ls ∪ N| + 1` own steps (`rank_locking_le`).

Lock acquisition (`smoAcquire`) never waits: a contending entity cancels instead (§4.4). In
the model it simply does not take the step.

**Clients are obstruction-free when no SMO is active.**
`solo_read`, `solo_delete`, `solo_update`, `solo_insert`: from any reachable state in
which no SMO entity is active, a client that runs alone finishes its operation in at most
five of its own steps. For insert, the leaf covering the key must have a free block;
otherwise an SMO (a split) is needed first. This is where IDU lock-freedom shows: client
steps never wait on any lock.
-/

@[expose] public section

namespace Faunus.Sys

open Faunus.Spec

variable {C : ℕ} {K V : Type} [LinearOrder K] {fpOf : K → Fingerprint}

/-! ### SMO ranks -/

/-- The rank of an SMO program counter: phase first (locking > unlocking > idle), then the
number of block FAAs still to do. -/
def SPc.rank : SPc C → ℕ ×ₗ ℕ
  | .idle => toLex (0, 0)
  | .locking Ls done => toLex (2, ((allBlocks Ls : Finset (ℕ × Fin C)) \ done).card)
  | .unlocking _ rem => toLex (1, rem.card)

/-- The locking phase takes at most `C · |Ls|` block-lock steps. -/
theorem rank_locking_le (Ls : Finset ℕ) (done : Finset (ℕ × Fin C)) :
    ((allBlocks Ls : Finset (ℕ × Fin C)) \ done).card ≤ Ls.card * C := by
  calc ((allBlocks Ls : Finset (ℕ × Fin C)) \ done).card
      ≤ (allBlocks Ls : Finset (ℕ × Fin C)).card := Finset.card_le_card Finset.sdiff_subset
    _ = Ls.card * C := by simp [allBlocks, Finset.card_product]

/-- **SMO steps make progress.** Every step that changes the program counter of an active SMO
entity strictly decreases its rank. -/
theorem smo_rank_lt {σ σ' : State C K V} {l : Option (Lbl K V)} (hs : Step fpOf σ l σ')
    {e : ℕ} (hne : σ.smos e ≠ .idle) (hch : σ'.smos e ≠ σ.smos e) :
    (σ'.smos e).rank < (σ.smos e).rank := by
  cases hs with
  | smoAcquire e' Ls he' _ _ =>
    by_cases he : e = e'
    · subst he; exact absurd he' hne
    · simp [Function.update_of_ne he] at hch
  | smoLock e' Ls done L j he' hL hj =>
    by_cases he : e = e'
    · subst he
      simp only [State.setSPc_smos, Function.update_self, he', SPc.rank]
      rw [Prod.Lex.toLex_lt_toLex]
      refine Or.inr ⟨rfl, ?_⟩
      rw [Finset.sdiff_insert]
      exact Finset.card_erase_lt_of_mem (by simp [hL, hj])
    · simp [Function.update_of_ne he] at hch
  | smoRestructure _ e' Ls N done he' _ R =>
    rw [R.smos] at hch ⊢
    by_cases he : e = e'
    · subst he
      simp only [Function.update_self, he', SPc.rank]
      rw [Prod.Lex.toLex_lt_toLex]
      exact Or.inl Nat.one_lt_two
    · simp [Function.update_of_ne he] at hch
  | smoUnlock e' Ls rem L j he' hj =>
    by_cases he : e = e'
    · subst he
      simp only [State.setSPc_smos, Function.update_self, he', SPc.rank]
      rw [Prod.Lex.toLex_lt_toLex]
      exact Or.inr ⟨rfl, Finset.card_erase_lt_of_mem hj⟩
    · simp [Function.update_of_ne he] at hch
  | smoRelease e' Ls he' =>
    by_cases he : e = e'
    · subst he
      simp only [State.setSPc_smos, Function.update_self, he', SPc.rank]
      rw [Prod.Lex.toLex_lt_toLex]
      exact Or.inl Nat.zero_lt_one
    · simp [Function.update_of_ne he] at hch
  | dedupCas => split_ifs at hch <;> simp at hch
  | _ => simp at hch

/-! ### The refresh restructuring -/

/-- Refill every free block of a leaf with tag `τ`, locked; keep occupied blocks. -/
def refreshLeaf (τ : ℕ) (l : LeafSt C K) : LeafSt C K :=
  { l with blocks := fun j => if (l.blocks j).free then ⟨true, true, 0, τ⟩ else l.blocks j }

/-- The trivial restructuring of the leaves `Ls`: nothing moves, and free blocks get a fresh
tag. -/
def refresh (σ : State C K V) (e : ℕ) (Ls : Finset ℕ) : State C K V :=
  { σ with
    leaves := fun L => if L ∈ Ls then refreshLeaf σ.next (σ.leaves L) else σ.leaves L
    next := σ.next + 1
    smos := Function.update σ.smos e (.unlocking (Ls ∪ ∅) (allBlocks (Ls ∪ ∅))) }

section Refresh

variable (σ : State C K V) (e : ℕ) (Ls : Finset ℕ)

theorem refresh_blk (L : ℕ) (j : Fin C) : (refresh σ e Ls).blk L j =
    if L ∈ Ls ∧ (σ.blk L j).free = true then ⟨true, true, 0, σ.next⟩ else σ.blk L j := by
  unfold refresh State.blk
  by_cases hL : L ∈ Ls <;> simp [hL, refreshLeaf]

theorem refresh_live (L : ℕ) : ((refresh σ e Ls).leaves L).live = (σ.leaves L).live := by
  unfold refresh; by_cases hL : L ∈ Ls <;> simp [hL, refreshLeaf]

theorem refresh_fences (L : ℕ) :
    ((refresh σ e Ls).leaves L).fences = (σ.leaves L).fences := by
  unfold refresh; by_cases hL : L ∈ Ls <;> simp [hL, refreshLeaf]

theorem refresh_lock (L : ℕ) : ((refresh σ e Ls).leaves L).lock = (σ.leaves L).lock := by
  unfold refresh; by_cases hL : L ∈ Ls <;> simp [hL, refreshLeaf]

theorem refresh_frame (L : ℕ) (hL : L ∉ Ls) : (refresh σ e Ls).leaves L = σ.leaves L := by
  simp [refresh, hL]

/-- An occupied block after refresh is the old block. -/
theorem refresh_blk_occ {L : ℕ} {j : Fin C} (hf : ((refresh σ e Ls).blk L j).free = false) :
    (refresh σ e Ls).blk L j = σ.blk L j := by
  rw [refresh_blk] at hf ⊢
  by_cases hc : L ∈ Ls ∧ (σ.blk L j).free = true
  · simp only [hc, and_self, ↓reduceIte] at hf
    cases hf
  · simp only [hc, ↓reduceIte]

end Refresh

/-- **The restructuring specification is satisfiable.** Refreshing the leaves an entity holds
and has fully locked is a valid `Restructure`. -/
theorem refresh_restructure {σ : State C K V} (h : Inv fpOf σ) {e : ℕ} {Ls : Finset ℕ}
    {done : Finset (ℕ × Fin C)} (he : σ.smos e = .locking Ls done) (hall : allBlocks Ls ⊆ done) :
    Restructure σ (refresh σ e Ls) e Ls ∅ := by
  have hm := h.mem
  have hheld : ∀ L ∈ Ls, L ∈ (σ.smos e).held := fun L hL => by simp [he, SPc.held, hL]
  have hT : ∀ L k, Target (refresh σ e Ls) L k ↔ Target σ L k := fun L k => by
    simp only [Target, refresh_live, refresh_fences]
  refine ⟨fun L hL _ => refresh_frame σ e Ls L hL, rfl, rfl, rfl, by simp [refresh], le_rfl,
    by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- locked
    intro L hL
    rw [Finset.union_empty] at hL
    refine ⟨by rw [refresh_lock]; exact (h.lock.node L).2 ⟨e, hheld L hL⟩, fun j => ?_⟩
    rw [refresh_blk]
    split_ifs
    · rfl
    · exact (h.lock.blk_iff_holder (hheld L hL) j).2 (by rw [he]; exact hall (by simp [hL]))
  · -- fresh
    intro L hL j hf
    rw [Finset.union_empty] at hL
    rw [refresh_blk] at hf ⊢
    split_ifs at hf ⊢ with hc
    · simp [refresh]
    · exact absurd hf (by simpa [hL] using hc)
  · -- moved
    intro L hL j hf
    rw [Finset.union_empty] at hL
    have hb := refresh_blk_occ σ e Ls hf
    rw [hb] at hf ⊢
    exact ⟨L, hL, j, hf, rfl, rfl⟩
  · -- kept
    intro L₀ hL₀ j₀ hf
    have hb : (refresh σ e Ls).blk L₀ j₀ = σ.blk L₀ j₀ := by
      rw [refresh_blk]; simp [hf]
    exact ⟨L₀, by simp [hL₀], j₀, by rw [hb]; exact hf, by rw [hb]⟩
  · -- inj
    intro L _ j L' _ j' hf hf' hp
    have hb := refresh_blk_occ σ e Ls hf
    have hb' := refresh_blk_occ σ e Ls hf'
    rw [hb] at hf hp
    rw [hb'] at hf' hp
    exact hm.inj L j L' j' hf hf' hp
  · -- placed
    intro L _ j hf
    have hb := refresh_blk_occ σ e Ls hf
    rw [hb] at hf ⊢
    obtain ⟨k, v, hkv, -, hTk⟩ := hm.occ L j hf
    refine ⟨by rw [refresh_live]; exact hTk.1, fun k' v' hkv' => ?_⟩
    rw [hkv] at hkv'
    simp only [Option.some.injEq, Prod.mk.injEq] at hkv'
    obtain ⟨rfl, rfl⟩ := hkv'
    rw [refresh_fences]; exact hTk.2
  · -- cover
    intro k
    simp only [Finset.union_empty, refresh_live, refresh_fences]
  · -- disjoint
    intro L _ L' _ k hl hl' hc hc'
    exact hm.disjoint L L' k ((hT L k).1 ⟨hl, hc⟩) ((hT L' k).1 ⟨hl', hc'⟩)

/-- **SMO entities never wait.** In every reachable state, an active SMO entity can take a
step of its own, whatever the other threads do. -/
theorem smo_enabled {σ : State C K V} (h : Inv fpOf σ) {e : ℕ} (hne : σ.smos e ≠ .idle) :
    ∃ σ', Step fpOf σ none σ' ∧ σ'.smos e ≠ σ.smos e := by
  cases hse : σ.smos e with
  | idle => exact absurd hse hne
  | locking Ls done =>
    by_cases hall : allBlocks Ls ⊆ done
    · refine ⟨refresh σ e Ls, .smoRestructure σ _ e Ls ∅ done hse hall
        (refresh_restructure h hse hall), ?_⟩
      simp [refresh]
    · obtain ⟨⟨L, j⟩, hx, hxd⟩ := Finset.not_subset.1 hall
      refine ⟨_, .smoLock σ e Ls done L j hse (by simpa using hx) hxd, ?_⟩
      simp only [State.setSPc_smos, Function.update_self, ne_eq, SPc.locking.injEq, true_and]
      intro hd
      exact hxd (hd ▸ Finset.mem_insert_self _ _)
  | unlocking Ls rem =>
    by_cases hrem : rem = ∅
    · subst hrem
      exact ⟨_, .smoRelease σ e Ls hse, by simp⟩
    · obtain ⟨⟨L, j⟩, hx⟩ := Finset.nonempty_of_ne_empty hrem
      refine ⟨_, .smoUnlock σ e Ls rem L j hse hx, ?_⟩
      simp only [State.setSPc_smos, Function.update_self, ne_eq, SPc.unlocking.injEq, true_and]
      intro hd
      have := Finset.notMem_erase (L, j) rem
      rw [hd] at this
      exact this hx

/-! ### Clients: obstruction-freedom -/

variable (fpOf) in
/-- A step of client `t` alone: nobody else's program counter changes. -/
def SoloStep (t : ℕ) (σ σ' : State C K V) : Prop :=
  ∃ l, Step fpOf σ l σ' ∧ (∀ t', t' ≠ t → σ'.clients t' = σ.clients t') ∧ σ'.smos = σ.smos

/-- No SMO entity is active. -/
def Quiet (σ : State C K V) : Prop := ∀ e, σ.smos e = .idle

theorem Quiet.unlocked {σ : State C K V} (h : Inv fpOf σ) (hq : Quiet σ) (L : ℕ) :
    (σ.leaves L).lock = false := by
  by_contra hc
  obtain ⟨e, he⟩ := (h.lock.node L).1 (by simpa using hc)
  simp [hq e, SPc.held] at he

theorem findHit_eq_none_iff {σ : State C K V} {L : ℕ} {k : K} :
    findHit fpOf σ L k = none ↔ ∀ j, ¬ IsHit fpOf σ L k j := by
  unfold findHit
  split_ifs with hex
  · simp only [false_iff, not_forall, not_not]; exact hex
  · simpa using hex

theorem firstFree_eq_none_iff {σ : State C K V} {L : ℕ} :
    firstFree σ L = none ↔ ∀ j, (σ.blk L j).free = false := by
  unfold firstFree
  split_ifs with hex
  · simp only [false_iff, not_forall]
    obtain ⟨j, hj⟩ := hex
    exact ⟨j, by simp [hj]⟩
  · simpa using hex

private theorem solo_setPc (σ σ₁ : State C K V) (hcl : σ₁.clients = σ.clients) (t : ℕ)
    (pc : Pc C K V) (t' : ℕ) (ht : t' ≠ t) : (σ₁.setPc t pc).clients t' = σ.clients t' := by
  simp [ht, hcl]

private theorem setPc_self (σ : State C K V) (t : ℕ) (pc : Pc C K V) :
    (σ.setPc t pc).clients t = pc := by
  simp

/-- **Read never waits.** A client running alone finishes `read k` in one step, from any
reachable state, even while SMOs are in progress. -/
theorem solo_read {σ : State C K V} (h : Inv fpOf σ) {t : ℕ} {k : K}
    (hc : σ.clients t = .ready (.read k) none) :
    ∃ σ' r, Relation.ReflTransGen (SoloStep fpOf t) σ σ' ∧ σ'.clients t = .ret (.read k) r := by
  obtain ⟨L, hT⟩ := h.mem.cover k
  exact ⟨_, _, .single ⟨_, .read σ t k L hc hT, solo_setPc σ σ rfl t _, rfl⟩, setPc_self _ _ _⟩

/-- **Delete is obstruction-free.** With no SMO active, a client running alone finishes
`delete k` in at most two steps. -/
theorem solo_delete {σ : State C K V} (h : Inv fpOf σ) (hq : Quiet σ) {t : ℕ} {k : K}
    (hc : σ.clients t = .ready (.delete k) none) :
    ∃ σ' r, Relation.ReflTransGen (SoloStep fpOf t) σ σ' ∧
      σ'.clients t = .ret (.delete k) r := by
  obtain ⟨L, hT⟩ := h.mem.cover k
  have hlk := hq.unlocked h L
  cases hf : findHit fpOf σ L k with
  | none =>
    exact ⟨_, _, .single ⟨_, .delAbsent σ t k L hc hT hlk hf, solo_setPc σ σ rfl t _, rfl⟩,
      setPc_self _ _ _⟩
  | some j =>
    refine ⟨_, _, .head ⟨_, .delFound σ t k L j hc hT hlk hf, solo_setPc σ σ rfl t _, rfl⟩
      (.single ⟨_, .delCasOk _ t k L j (σ.blk L j) (by simp) (by simp),
        solo_setPc _ _ (by simp) t _, by simp⟩), setPc_self _ _ _⟩

/-- **Update is obstruction-free.** With no SMO active, a client running alone finishes
`update k v` in at most three steps. -/
theorem solo_update {σ : State C K V} (h : Inv fpOf σ) (hq : Quiet σ) {t : ℕ} {k : K} {v : V}
    (hc : σ.clients t = .ready (.update k v) none) :
    ∃ σ' r, Relation.ReflTransGen (SoloStep fpOf t) σ σ' ∧
      σ'.clients t = .ret (.update k v) r := by
  obtain ⟨L, hT⟩ := h.mem.cover k
  have hlk := hq.unlocked h L
  have s1 : SoloStep fpOf t σ ((σ.allocItem (k, v)).setPc t (.ready (.update k v) (some σ.next))) :=
    ⟨_, .alloc σ t _ k v hc (Or.inr rfl), solo_setPc _ _ (by simp) t _, rfl⟩
  have hT1 : Target ((σ.allocItem (k, v)).setPc t (.ready (.update k v) (some σ.next))) L k := by
    simpa [Target] using hT
  cases hf : findHit fpOf ((σ.allocItem (k, v)).setPc t (.ready (.update k v) (some σ.next))) L k
    with
  | none =>
    exact ⟨_, _, .head s1 (.single ⟨_, .updAbsent _ t k v σ.next L (by simp) hT1
      (by simpa using hlk) hf, solo_setPc _ _ rfl t _, rfl⟩), setPc_self _ _ _⟩
  | some j =>
    exact ⟨_, _, .head s1 (.head ⟨_, .updFound _ t k v σ.next L j (by simp) hT1
      (by simpa using hlk) hf, solo_setPc _ _ rfl t _, rfl⟩
      (.single ⟨_, .updCasOk _ t k v σ.next L j (σ.blk L j) (by simp) (by simp),
        solo_setPc _ _ (by simp) t _, by simp⟩)), setPc_self _ _ _⟩

/-- **Insert is obstruction-free when its leaf has room.** With no SMO active and a free
block in the leaf covering `k`, a client running alone finishes `insert k v` in at most five
steps (alloc, leaf read, CAS, duplicate check, done). -/
theorem solo_insert {σ : State C K V} (h : Inv fpOf σ) (hq : Quiet σ) {t : ℕ} {k : K} {v : V}
    (hc : σ.clients t = .ready (.insert k v) none)
    (hroom : ∀ L, Target σ L k → ∃ j, (σ.blk L j).free = true) :
    ∃ σ' r, Relation.ReflTransGen (SoloStep fpOf t) σ σ' ∧
      σ'.clients t = .ret (.insert k v) r := by
  obtain ⟨L, hT⟩ := h.mem.cover k
  have hlk := hq.unlocked h L
  set σ₁ := (σ.allocItem (k, v)).setPc t (.ready (.insert k v) (some σ.next)) with hσ₁
  have s1 : SoloStep fpOf t σ σ₁ :=
    ⟨_, .alloc σ t _ k v hc (Or.inl rfl), solo_setPc _ _ (by simp) t _, rfl⟩
  have hc1 : σ₁.clients t = .ready (.insert k v) (some σ.next) := by simp [hσ₁]
  have hT1 : Target σ₁ L k := by simpa [hσ₁, Target] using hT
  have hlk1 : (σ₁.leaves L).lock = false := by simpa [hσ₁] using hlk
  have hcl1 : ∀ t', t' ≠ t → σ₁.clients t' = σ.clients t' := solo_setPc _ _ (by simp) t _
  cases hf : findHit fpOf σ₁ L k with
  | some j =>
    exact ⟨_, _, .head s1 (.single ⟨_, .insFound σ₁ t k v σ.next L j hc1 hT1 hlk1 hf,
      fun t' ht => by rw [solo_setPc σ₁ σ₁ rfl t _ t' ht, hcl1 t' ht], by simp [hσ₁]⟩),
      setPc_self _ _ _⟩
  | none =>
    obtain ⟨j₀, hj₀⟩ := hroom L hT
    cases hff : firstFree σ₁ L with
    | none =>
      exact absurd ((firstFree_eq_none_iff.1 hff) j₀) (by simpa [hσ₁] using hj₀)
    | some j =>
      set σ₂ := σ₁.setPc t (.insCas k v σ.next L j (σ₁.blk L j)) with hσ₂
      set σ₃ := (σ₂.setBlk L j (.occ (fpOf k) σ.next)).setPc t (.dedup k v L) with hσ₃
      have hhits : ∀ i, IsHit fpOf σ₃ L k i → i = j := by
        intro i hi
        by_contra hij
        have hb : σ₃.blk L i = σ₁.blk L i := by
          simp [hσ₃, hσ₂, hij]
        have : IsHit fpOf σ₁ L k i := by
          obtain ⟨a, b, c⟩ := hi
          refine ⟨by rw [← hb]; exact a, by rw [← hb]; exact b, ?_⟩
          rw [← hb]; simpa [hσ₃, hσ₂] using c
        exact (findHit_eq_none_iff.1 hf) i this
      have s2 : SoloStep fpOf t σ₁ σ₂ :=
        ⟨_, .insTry σ₁ t k v σ.next L j hc1 hT1 hlk1 hf hff, solo_setPc _ _ rfl t _, rfl⟩
      have s3 : SoloStep fpOf t σ₂ σ₃ :=
        ⟨_, .insCasOk σ₂ t k v σ.next L j (σ₁.blk L j) (by simp [hσ₂]) (by simp [hσ₂]),
          solo_setPc _ _ (by simp) t _, by simp [hσ₃]⟩
      have s4 : SoloStep fpOf t σ₃ (σ₃.setPc t (.ret (.insert k v) (.done true))) :=
        ⟨_, .dedupDone σ₃ t k v L (by simp [hσ₃])
          (fun i j' hi hj' => (hhits i hi).trans (hhits j' hj').symm),
          solo_setPc _ _ rfl t _, rfl⟩
      exact ⟨_, _, .head s1 (.head s2 (.head s3 (.single s4))), setPc_self _ _ _⟩

end Faunus.Sys

end
