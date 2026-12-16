module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Prod
public import Faunus.Basic
public import Faunus.Layout.KVBlock
public import Faunus.Spec.KVStore

/-!
# The Faunus system state

The global state of a Faunus deployment: memory-server contents (leaves and KV-items), the
local state of every client, and the local state of every trusted SMO entity.

## Modeling decisions (see `docs/PLAN.md`)

* **Blocks.** A KV-block is the structure `Blk`: free bit, lock bit, fingerprint and a
  pointer field `ptr : ℕ`. In the real system, the pointer and the random refill of a freed
  block share the 62 low bits of the word. Here `ptr` is an *unbounded tag*. Every pointer
  and every refill value the system writes is fresh, taken from the counter `next`. This is
  the freshness oracle that replaces randomness (no ABA). `Faunus.Probability` bounds the
  probability that real 62-bit randomness breaks it. Changing only the lock bit through
  `FAA (±1)` agrees with the 64-bit encoding by `KVBlock.faa_inc_eq_setLock`.
* **Leaves.** Each leaf has a node lock, a liveness flag (`live = false` models
  level = −1 and never-allocated slots), fence keys and exactly `C` blocks. Leaves are
  addressed by `ℕ`. Ids at or above `nextLeaf` are unallocated.
* **KV-items** are immutable once written, and their memory is never reused. The paper
  allows reuse but has readers detect it by checksum and retry (§4.3). A detected reuse is a
  retry, which is a stutter step, so leaving reuse out loses no safety-relevant behavior.
* **Internal nodes and the client cache** are not modeled. A client may read *any* leaf and
  must validate it (live, fences cover the key) before using it. This over-approximates
  every routing strategy (B-link traversal, stale caches), so safety holds whatever the
  index layer does (see `docs/PLAN.md`).
-/

@[expose] public section

namespace Faunus.Sys

open Faunus.Spec

/-- A system-level KV-block. `ptr` is the item pointer when occupied, and the (fresh) random
refill tag when free. -/
structure Blk where
  free : Bool
  lock : Bool
  fp : Fingerprint
  ptr : ℕ
  deriving DecidableEq

namespace Blk

/-- The block with its lock bit cleared. -/
def unl (b : Blk) : Blk := { b with lock := false }

/-- An occupied, unlocked block: what `insert` and `update` write (§3.2). -/
def occ (fp : Fingerprint) (p : ℕ) : Blk := ⟨false, false, fp, p⟩

/-- A free, unlocked block with refill tag `τ`: what `delete` and SMOs write (§3.2, §3.3). -/
def freed (τ : ℕ) : Blk := ⟨true, false, 0, τ⟩

/-- `RDMA_FAA (+1)` on a block. On an unlocked block it sets the lock bit, as on the real
64-bit word (`KVBlock.faa_inc_eq_setLock`). On a locked block the real addition carries into
the free bit (`KVBlock.faa_inc_locked_flips_free`); we model that corruption on the low
bits. `Faunus.Sys.Inv` shows this branch is unreachable. -/
def faaInc (b : Blk) : Blk :=
  if b.lock then { b with lock := false, free := !b.free } else { b with lock := true }

/-- `RDMA_FAA (-1)` on a block: clears a set lock bit. On an unlocked block the real
subtraction borrows; as for `faaInc`, this branch is unreachable. -/
def faaDec (b : Blk) : Blk :=
  if b.lock then { b with lock := false } else { b with lock := true, free := !b.free }

@[simp] theorem unl_free (b : Blk) : b.unl.free = b.free := rfl
@[simp] theorem unl_ptr (b : Blk) : b.unl.ptr = b.ptr := rfl
@[simp] theorem unl_fp (b : Blk) : b.unl.fp = b.fp := rfl
@[simp] theorem unl_lock (b : Blk) : b.unl.lock = false := rfl
@[simp] theorem occ_free (fp p) : (occ fp p).free = false := rfl
@[simp] theorem occ_lock (fp p) : (occ fp p).lock = false := rfl
@[simp] theorem occ_ptr (fp p) : (occ fp p).ptr = p := rfl
@[simp] theorem occ_fp (fp p) : (occ fp p).fp = fp := rfl
@[simp] theorem freed_free (τ) : (freed τ).free = true := rfl
@[simp] theorem freed_lock (τ) : (freed τ).lock = false := rfl
@[simp] theorem freed_ptr (τ) : (freed τ).ptr = τ := rfl

theorem faaInc_of_unlocked {b : Blk} (h : b.lock = false) :
    b.faaInc = { b with lock := true } := by
  simp [faaInc, h]

theorem faaDec_of_locked {b : Blk} (h : b.lock = true) :
    b.faaDec = { b with lock := false } := by
  simp [faaDec, h]

end Blk

/-- A leaf node in MS memory. -/
structure LeafSt (C : ℕ) (K : Type) where
  /-- The node-grained exclusive lock (§3.3). -/
  lock : Bool
  /-- `false` iff the leaf is deleted (level −1) or was never allocated. -/
  live : Bool
  fences : Fences K
  blocks : Fin C → Blk

/-- Client program counter. The operation being executed can always be recovered from it
(`Pc.op?`). Fields: `p` is the KV-item the client allocated (insert/update), `L` a leaf,
`j` a block index, `w` the block value the client read and now expects in its CAS. -/
inductive Pc (C : ℕ) (K V : Type) where
  /-- No pending operation. -/
  | idle
  /-- Operation `op` invoked. Next step: (allocate the item, then) read a leaf. -/
  | ready (op : Op K V) (p : Option ℕ)
  /-- `insert k v`: about to CAS free block `j` of leaf `L` from `w` to point to item `p`. -/
  | insCas (k : K) (v : V) (p : ℕ) (L : ℕ) (j : Fin C) (w : Blk)
  /-- `insert k v` succeeded. Re-read `L` to detect duplicates (§4.5). -/
  | dedup (k : K) (v : V) (L : ℕ)
  /-- Duplicate found: about to CAS-free block `j` of `L`, which holds `w` (§4.5). -/
  | dedupCas (k : K) (v : V) (L : ℕ) (j : Fin C) (w : Blk)
  /-- `delete k`: about to CAS occupied block `j` of `L` from `w` to a free block. -/
  | delCas (k : K) (L : ℕ) (j : Fin C) (w : Blk)
  /-- `update k v`: about to CAS block `j` of `L` from `w` to point to item `p`. -/
  | updCas (k : K) (v : V) (p : ℕ) (L : ℕ) (j : Fin C) (w : Blk)
  /-- Operation `op` finished with response `r`, not yet returned. -/
  | ret (op : Op K V) (r : Resp V)

namespace Pc

variable {C : ℕ} {K V : Type}

/-- The pending operation, if any. -/
def op? : Pc C K V → Option (Op K V)
  | idle => none
  | ready op _ => some op
  | insCas k v .. => some (.insert k v)
  | dedup k v _ => some (.insert k v)
  | dedupCas k v .. => some (.insert k v)
  | delCas k .. => some (.delete k)
  | updCas k v .. => some (.update k v)
  | ret op _ => some op

end Pc

/-- SMO-entity program counter (§3.3, Fig. 5). An SMO entity holds the node locks of the
leaves `Ls`.
* `locking Ls done`: it has FAA-locked the blocks in `done` so far;
* `unlocking Ls rem`: restructuring is done, and the blocks in `rem` are still to be
  FAA-unlocked. -/
inductive SPc (C : ℕ) where
  | idle
  | locking (Ls : Finset ℕ) (done : Finset (ℕ × Fin C))
  | unlocking (Ls : Finset ℕ) (rem : Finset (ℕ × Fin C))

namespace SPc

variable {C : ℕ}

/-- Leaves whose node lock this entity holds. -/
def held : SPc C → Finset ℕ
  | idle => ∅
  | locking Ls _ => Ls
  | unlocking Ls _ => Ls

/-- Blocks whose lock bit this entity has set and not yet cleared. -/
def lockedBlocks : SPc C → Finset (ℕ × Fin C)
  | idle => ∅
  | locking _ done => done
  | unlocking _ rem => rem

end SPc

/-- The global state. -/
structure State (C : ℕ) (K V : Type) where
  leaves : ℕ → LeafSt C K
  /-- KV-item store: item pointer ↦ (key, value). -/
  items : ℕ → Option (K × V)
  /-- Fresh-value counter for item pointers and refill tags. -/
  next : ℕ
  /-- Leaf ids `≥ nextLeaf` are unallocated. -/
  nextLeaf : ℕ
  clients : ℕ → Pc C K V
  smos : ℕ → SPc C

namespace State

variable {C : ℕ} {K V : Type}

/-- Block `j` of leaf `L`. -/
def blk (σ : State C K V) (L : ℕ) (j : Fin C) : Blk := (σ.leaves L).blocks j

/-- Replace block `j` of leaf `L`. -/
def setBlk (σ : State C K V) (L : ℕ) (j : Fin C) (b : Blk) : State C K V :=
  let l : LeafSt C K := { σ.leaves L with blocks := Function.update (σ.leaves L).blocks j b }
  { σ with leaves := Function.update σ.leaves L l }

/-- Set the program counter of client `t`. -/
def setPc (σ : State C K V) (t : ℕ) (pc : Pc C K V) : State C K V :=
  { σ with clients := Function.update σ.clients t pc }

/-- Set the program counter of SMO entity `e`. -/
def setSPc (σ : State C K V) (e : ℕ) (s : SPc C) : State C K V :=
  { σ with smos := Function.update σ.smos e s }

/-- Set the node-lock bit of every leaf in `Ls`. -/
def setLocks (σ : State C K V) (Ls : Finset ℕ) (b : Bool) : State C K V :=
  { σ with leaves := fun L => if L ∈ Ls then ({ σ.leaves L with lock := b }) else σ.leaves L }

@[simp] theorem blk_setBlk (σ : State C K V) (L : ℕ) (j : Fin C) (b : Blk) (L' : ℕ)
    (j' : Fin C) : (σ.setBlk L j b).blk L' j' = if L' = L ∧ j' = j then b else σ.blk L' j' := by
  unfold blk setBlk
  by_cases hL : L' = L
  · subst hL; by_cases hj : j' = j
    · subst hj; simp
    · simp [hj]
  · simp [hL]

@[simp] theorem leaves_setBlk_live (σ : State C K V) (L j b L') :
    ((σ.setBlk L j b).leaves L').live = (σ.leaves L').live := by
  unfold setBlk; by_cases h : L' = L <;> simp [h]

@[simp] theorem leaves_setBlk_lock (σ : State C K V) (L j b L') :
    ((σ.setBlk L j b).leaves L').lock = (σ.leaves L').lock := by
  unfold setBlk; by_cases h : L' = L <;> simp [h]

@[simp] theorem leaves_setBlk_fences (σ : State C K V) (L j b L') :
    ((σ.setBlk L j b).leaves L').fences = (σ.leaves L').fences := by
  unfold setBlk; by_cases h : L' = L <;> simp [h]

@[simp] theorem setBlk_items (σ : State C K V) (L j b) : (σ.setBlk L j b).items = σ.items := rfl
@[simp] theorem setBlk_next (σ : State C K V) (L j b) : (σ.setBlk L j b).next = σ.next := rfl
@[simp] theorem setBlk_nextLeaf (σ : State C K V) (L j b) :
    (σ.setBlk L j b).nextLeaf = σ.nextLeaf := rfl
@[simp] theorem setBlk_clients (σ : State C K V) (L j b) :
    (σ.setBlk L j b).clients = σ.clients := rfl
@[simp] theorem setBlk_smos (σ : State C K V) (L j b) : (σ.setBlk L j b).smos = σ.smos := rfl

@[simp] theorem setPc_leaves (σ : State C K V) (t pc) : (σ.setPc t pc).leaves = σ.leaves := rfl
@[simp] theorem setPc_items (σ : State C K V) (t pc) : (σ.setPc t pc).items = σ.items := rfl
@[simp] theorem setPc_next (σ : State C K V) (t pc) : (σ.setPc t pc).next = σ.next := rfl
@[simp] theorem setPc_nextLeaf (σ : State C K V) (t pc) :
    (σ.setPc t pc).nextLeaf = σ.nextLeaf := rfl
@[simp] theorem setPc_smos (σ : State C K V) (t pc) : (σ.setPc t pc).smos = σ.smos := rfl
@[simp] theorem setPc_clients (σ : State C K V) (t pc) :
    (σ.setPc t pc).clients = Function.update σ.clients t pc := rfl
@[simp] theorem blk_setPc (σ : State C K V) (t pc L j) : (σ.setPc t pc).blk L j = σ.blk L j :=
  rfl

@[simp] theorem setSPc_leaves (σ : State C K V) (e s) : (σ.setSPc e s).leaves = σ.leaves := rfl
@[simp] theorem setSPc_items (σ : State C K V) (e s) : (σ.setSPc e s).items = σ.items := rfl
@[simp] theorem setSPc_next (σ : State C K V) (e s) : (σ.setSPc e s).next = σ.next := rfl
@[simp] theorem setSPc_nextLeaf (σ : State C K V) (e s) :
    (σ.setSPc e s).nextLeaf = σ.nextLeaf := rfl
@[simp] theorem setSPc_clients (σ : State C K V) (e s) :
    (σ.setSPc e s).clients = σ.clients := rfl
@[simp] theorem setSPc_smos (σ : State C K V) (e s) :
    (σ.setSPc e s).smos = Function.update σ.smos e s := rfl
@[simp] theorem blk_setSPc (σ : State C K V) (e s L j) : (σ.setSPc e s).blk L j = σ.blk L j :=
  rfl

@[simp] theorem setLocks_items (σ : State C K V) (Ls b) : (σ.setLocks Ls b).items = σ.items :=
  rfl
@[simp] theorem setLocks_next (σ : State C K V) (Ls b) : (σ.setLocks Ls b).next = σ.next := rfl
@[simp] theorem setLocks_nextLeaf (σ : State C K V) (Ls b) :
    (σ.setLocks Ls b).nextLeaf = σ.nextLeaf := rfl
@[simp] theorem setLocks_clients (σ : State C K V) (Ls b) :
    (σ.setLocks Ls b).clients = σ.clients := rfl
@[simp] theorem setLocks_smos (σ : State C K V) (Ls b) : (σ.setLocks Ls b).smos = σ.smos := rfl
@[simp] theorem blk_setLocks (σ : State C K V) (Ls b L j) :
    (σ.setLocks Ls b).blk L j = σ.blk L j := by
  unfold blk setLocks; by_cases h : L ∈ Ls <;> simp [h]
@[simp] theorem setLocks_live (σ : State C K V) (Ls b L) :
    ((σ.setLocks Ls b).leaves L).live = (σ.leaves L).live := by
  unfold setLocks; by_cases h : L ∈ Ls <;> simp [h]
@[simp] theorem setLocks_fences (σ : State C K V) (Ls b L) :
    ((σ.setLocks Ls b).leaves L).fences = (σ.leaves L).fences := by
  unfold setLocks; by_cases h : L ∈ Ls <;> simp [h]
theorem setLocks_lock (σ : State C K V) (Ls b L) :
    ((σ.setLocks Ls b).leaves L).lock = if L ∈ Ls then b else (σ.leaves L).lock := by
  unfold setLocks; by_cases h : L ∈ Ls <;> simp [h]

/-- Draw the next fresh value (used as a refill tag). -/
def bump (σ : State C K V) : State C K V := { σ with next := σ.next + 1 }

/-- Allocate the next fresh pointer and write the KV-item `x` there. -/
def allocItem (σ : State C K V) (x : K × V) : State C K V :=
  { σ with items := Function.update σ.items σ.next (some x), next := σ.next + 1 }

@[simp] theorem bump_leaves (σ : State C K V) : σ.bump.leaves = σ.leaves := rfl
@[simp] theorem bump_items (σ : State C K V) : σ.bump.items = σ.items := rfl
@[simp] theorem bump_next (σ : State C K V) : σ.bump.next = σ.next + 1 := rfl
@[simp] theorem bump_nextLeaf (σ : State C K V) : σ.bump.nextLeaf = σ.nextLeaf := rfl
@[simp] theorem bump_clients (σ : State C K V) : σ.bump.clients = σ.clients := rfl
@[simp] theorem bump_smos (σ : State C K V) : σ.bump.smos = σ.smos := rfl
@[simp] theorem blk_bump (σ : State C K V) (L j) : σ.bump.blk L j = σ.blk L j := rfl

@[simp] theorem allocItem_leaves (σ : State C K V) (x) : (σ.allocItem x).leaves = σ.leaves := rfl
@[simp] theorem allocItem_items (σ : State C K V) (x) :
    (σ.allocItem x).items = Function.update σ.items σ.next (some x) := rfl
@[simp] theorem allocItem_next (σ : State C K V) (x) : (σ.allocItem x).next = σ.next + 1 := rfl
@[simp] theorem allocItem_nextLeaf (σ : State C K V) (x) :
    (σ.allocItem x).nextLeaf = σ.nextLeaf := rfl
@[simp] theorem allocItem_clients (σ : State C K V) (x) :
    (σ.allocItem x).clients = σ.clients := rfl
@[simp] theorem allocItem_smos (σ : State C K V) (x) : (σ.allocItem x).smos = σ.smos := rfl
@[simp] theorem blk_allocItem (σ : State C K V) (x L j) : (σ.allocItem x).blk L j = σ.blk L j :=
  rfl

end State

/-- All blocks of the leaves in `Ls`. -/
def allBlocks {C : ℕ} (Ls : Finset ℕ) : Finset (ℕ × Fin C) := Ls ×ˢ Finset.univ

@[simp] theorem mem_allBlocks {C : ℕ} {Ls : Finset ℕ} {L : ℕ} {j : Fin C} :
    (L, j) ∈ (allBlocks Ls : Finset (ℕ × Fin C)) ↔ L ∈ Ls := by
  simp [allBlocks]

section Initial

variable {C : ℕ} {K V : Type}

/-- A never-allocated leaf slot: dead, unlocked, every block free with tag `0`. -/
def deadLeaf : LeafSt C K := ⟨false, false, Fences.univ, fun _ => Blk.freed 0⟩

/-- The initial tree: a single live leaf, number `0`, covering the whole key space and
holding no keys. -/
def rootLeaf : LeafSt C K := ⟨false, true, Fences.univ, fun _ => Blk.freed 0⟩

/-- The initial state: an empty store, idle clients and SMO entities. -/
def init : State C K V where
  leaves := fun L => if L = 0 then rootLeaf else deadLeaf
  items := fun _ => none
  next := 1
  nextLeaf := 1
  clients := fun _ => .idle
  smos := fun _ => .idle

end Initial

end Faunus.Sys

end
