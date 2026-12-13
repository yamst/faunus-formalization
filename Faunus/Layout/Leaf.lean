module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fin.Tuple.Basic
public import Faunus.Basic
public import Faunus.Layout.KVBlock

/-!
# Leaf nodes (paper §3.1, Fig. 3)

A leaf has a header (node lock, level, fence keys, checksum) followed by **exactly `C`**
KV-blocks. Unlike a textbook B+Tree, the blocks are *not* sorted, and free blocks may sit
between occupied ones (§3.1). An IDU therefore only ever rewrites one block.

This file gives the *snapshot* view of a leaf: the value of its fields at one instant.
Week 2 models how a client obtains a possibly torn snapshot by a non-atomic `RDMA_READ`.
In this file:

* `Leaf.block`, `IsFree`, `IsOccupied`: the decoded view of each block;
* `Leaf.fpHits`: the blocks whose fingerprint matches a key's (§3.2, read step i);
* `Leaf.firstFree?`: the block `insert` tries to capture (§3.2, insert step ii), and why it
  is the *first* free one;
* `Leaf.occupancy`: what the watermarks compare against (§3.3).
-/

@[expose] public section

namespace Faunus

/-- Snapshot of a leaf node. The header checksum is modeled in Week 2; the sibling pointer is
part of the tree structure (Week 3). -/
structure Leaf (C : ℕ) (K : Type) where
  /-- The node-grained exclusive lock, taken only by SMOs (§3.3). -/
  lock : Bool
  /-- Node level: `0` for leaves; an SMO sets it to `-1` when it deletes the node (§3.3). -/
  level : ℤ
  /-- The key range this leaf is responsible for. -/
  fences : Fences K
  /-- The `C` raw KV-block words. -/
  blocks : Fin C → Word

namespace Leaf

variable {C : ℕ} {K : Type}

/-- The decoded `i`-th block. -/
def block (l : Leaf C K) (i : Fin C) : KVBlock := KVBlock.decode (l.blocks i)

/-- Block `i` is free. -/
def IsFree (l : Leaf C K) (i : Fin C) : Prop := (l.block i).free = true

/-- Block `i` is occupied. -/
def IsOccupied (l : Leaf C K) (i : Fin C) : Prop := (l.block i).free = false

instance (l : Leaf C K) : DecidablePred l.IsFree := fun i =>
  inferInstanceAs (Decidable ((l.block i).free = true))

instance (l : Leaf C K) : DecidablePred l.IsOccupied := fun i =>
  inferInstanceAs (Decidable ((l.block i).free = false))

theorem isOccupied_iff_not_isFree (l : Leaf C K) (i : Fin C) :
    l.IsOccupied i ↔ ¬ l.IsFree i := by
  simp [IsOccupied, IsFree]

/-- A leaf is deleted iff an SMO has set its level to `-1`. -/
def IsDeleted (l : Leaf C K) : Prop := l.level = -1

/-! ### Fingerprint hits (§3.2) -/

/-- The occupied blocks whose fingerprint equals `f`. A read or IDU on key `k` with
fingerprint `f` fetches exactly these blocks' KV-items to check for a full-key match. -/
def fpHits (l : Leaf C K) (f : Fingerprint) : Finset (Fin C) :=
  Finset.univ.filter fun i => l.IsOccupied i ∧ (l.block i).fp = f

theorem mem_fpHits {l : Leaf C K} {f : Fingerprint} {i : Fin C} :
    i ∈ l.fpHits f ↔ l.IsOccupied i ∧ (l.block i).fp = f := by
  simp [fpHits]

/-! ### First free block (§3.2, insert step ii) -/

/-- The *first* (lowest-index) free block, if any. Always picking the first free block is
what makes the duplicate-resolution rule of §4.5 ("the first (leftmost) of the two
KV-blocks remains") well-defined. -/
def firstFree? (l : Leaf C K) : Option (Fin C) :=
  if h : ∃ i, l.IsFree i then some (Fin.find l.IsFree h) else none

theorem firstFree?_isFree {l : Leaf C K} {i : Fin C} (h : l.firstFree? = some i) :
    l.IsFree i := by
  unfold firstFree? at h
  split_ifs at h with hex
  cases h
  exact Fin.find_spec hex

theorem firstFree?_min {l : Leaf C K} {i j : Fin C} (h : l.firstFree? = some i)
    (hj : j < i) : ¬ l.IsFree j := by
  unfold firstFree? at h
  split_ifs at h with hex
  cases h
  exact Fin.find_min hex hj

theorem firstFree?_eq_some_iff {l : Leaf C K} {i : Fin C} :
    l.firstFree? = some i ↔ l.IsFree i ∧ ∀ j < i, ¬ l.IsFree j := by
  refine ⟨fun h => ⟨firstFree?_isFree h, fun _ hj => firstFree?_min h hj⟩, ?_⟩
  rintro ⟨hi, hmin⟩
  have hex : ∃ i, l.IsFree i := ⟨i, hi⟩
  simp only [firstFree?, hex, dite_true, Option.some.injEq]
  exact (Fin.find_eq_iff hex).2 ⟨hi, hmin⟩

/-- No free block means the leaf is full; then `insert` triggers a split (§3.2, step ii). -/
theorem firstFree?_eq_none_iff {l : Leaf C K} :
    l.firstFree? = none ↔ ∀ i, l.IsOccupied i := by
  simp only [firstFree?, isOccupied_iff_not_isFree]
  split_ifs with hex
  · simp only [false_iff, not_forall, not_not]
    exact hex
  · simpa using hex

/-! ### Occupancy and watermarks (§3.3) -/

/-- Number of occupied blocks. -/
def occupancy (l : Leaf C K) : ℕ := (Finset.univ.filter l.IsOccupied).card

theorem occupancy_le (l : Leaf C K) : l.occupancy ≤ C := by
  simpa [occupancy] using Finset.card_filter_le (Finset.univ : Finset (Fin C)) l.IsOccupied

/-- A leaf has no free block exactly when its occupancy is `C`. -/
theorem occupancy_eq_iff_full (l : Leaf C K) :
    l.occupancy = C ↔ ∀ i, l.IsOccupied i := by
  simp only [occupancy]
  constructor
  · intro h i
    have := Finset.filter_card_eq (s := Finset.univ) (p := l.IsOccupied)
      (by simpa using h) i (Finset.mem_univ i)
    exact this
  · intro h
    rw [Finset.filter_true_of_mem (fun i _ => h i)]
    simp

/-- The leaf should be split (§3.3, upper watermark). -/
def NeedsSplit (P : Params) (l : Leaf P.C K) : Prop := P.upper < l.occupancy

/-- The leaf should be released (§3.3, lower watermark). -/
def NeedsRelease (P : Params) (l : Leaf P.C K) : Prop := l.occupancy < P.lower

/-- With sane watermarks, a leaf never needs a split and a release at once. -/
theorem not_needsSplit_and_needsRelease (P : Params) (l : Leaf P.C K) :
    ¬ (l.NeedsSplit P ∧ l.NeedsRelease P) := by
  rintro ⟨h₁, h₂⟩
  unfold NeedsSplit at h₁; unfold NeedsRelease at h₂
  have := P.lower_le_upper
  omega

/-! ### Single-block updates

Every non-SMO IDU changes exactly one block word (by CAS). These lemmas describe a leaf
after such a change. -/

/-- The leaf with block `i` replaced by the word `w`. -/
def setBlock (l : Leaf C K) (i : Fin C) (w : Word) : Leaf C K :=
  { l with blocks := Function.update l.blocks i w }

@[simp] theorem setBlock_block_self (l : Leaf C K) (i : Fin C) (w : Word) :
    (l.setBlock i w).block i = KVBlock.decode w := by
  simp [setBlock, block]

@[simp] theorem setBlock_block_other (l : Leaf C K) {i j : Fin C} (h : j ≠ i) (w : Word) :
    (l.setBlock i w).block j = l.block j := by
  simp [setBlock, block, Function.update_of_ne h]

@[simp] theorem setBlock_fences (l : Leaf C K) (i : Fin C) (w : Word) :
    (l.setBlock i w).fences = l.fences := rfl

@[simp] theorem setBlock_lock (l : Leaf C K) (i : Fin C) (w : Word) :
    (l.setBlock i w).lock = l.lock := rfl

/-- An insert that captures a free block increases the occupancy by exactly one. -/
theorem occupancy_setBlock_occupy (l : Leaf C K) {i : Fin C} (hi : l.IsFree i)
    (fp : Fingerprint) (ptr : ItemPtr) :
    (l.setBlock i (KVBlock.occupied fp ptr).encode).occupancy = l.occupancy + 1 := by
  have hset : Finset.univ.filter (l.setBlock i (KVBlock.occupied fp ptr).encode).IsOccupied =
      insert i (Finset.univ.filter l.IsOccupied) := by
    ext j
    by_cases hj : j = i
    · subst hj; simp [IsOccupied]
    · simp [IsOccupied, hj]
  have hnot : i ∉ Finset.univ.filter l.IsOccupied := by
    simpa [isOccupied_iff_not_isFree] using hi
  simp only [occupancy, hset, Finset.card_insert_of_notMem hnot]

/-- A delete that frees an occupied block decreases the occupancy by exactly one. -/
theorem occupancy_setBlock_free (l : Leaf C K) {i : Fin C} (hi : l.IsOccupied i)
    (fp : Fingerprint) (ptr : ItemPtr) :
    (l.setBlock i (KVBlock.freed fp ptr).encode).occupancy + 1 = l.occupancy := by
  have hset : Finset.univ.filter (l.setBlock i (KVBlock.freed fp ptr).encode).IsOccupied =
      (Finset.univ.filter l.IsOccupied).erase i := by
    ext j
    by_cases hj : j = i
    · subst hj; simp [IsOccupied]
    · simp [IsOccupied, hj]
  have hmem : i ∈ Finset.univ.filter l.IsOccupied := by simpa using hi
  simp only [occupancy, hset]
  exact Finset.card_erase_add_one hmem

end Leaf

end Faunus

end
