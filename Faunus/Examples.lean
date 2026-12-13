module

public import Mathlib.Data.Fin.VecNotation
public import Faunus.Layout.Leaf
public import Faunus.Model.RDMA
public import Faunus.Spec.KVStore

/-!
# Executable sanity checks

Small concrete instances that are evaluated or decided by the kernel. They guard against
modeling mistakes (wrong bit order, off-by-one in the layout) that the abstract lemmas
might not catch. Every `example` here is checked on every `lake build`.
-/

@[expose] public section

namespace Faunus.Examples

open KVBlock

/-- An occupied block with fingerprint `0xABC` and pointer `5`. -/
def blk₁ : KVBlock := occupied 0xABC 5

/-- Its raw word: fingerprint in the top 12 bits, `5 <<< 2` in the pointer field, free and
lock bits clear. -/
example : blk₁.encode = 0xABC0000000000014#64 := by decide +kernel

/-- A freed block with fingerprint and pointer all ones has the free bit set. -/
example : (freed 0xFFF (BitVec.allOnes 50)).encode = 0xFFFFFFFFFFFFFFFE#64 := by decide +kernel

/-- FAA(+1) on the occupied block sets exactly the lock bit. -/
example : decode (blk₁.encode + 1) = { blk₁ with lock := true } := by decide +kernel

/-- A leaf with `C = 4`: blocks 0 and 2 occupied, 1 and 3 free. -/
def leaf₁ : Leaf 4 ℕ where
  lock := false
  level := 0
  fences := ⟨(10 : ℕ), (20 : ℕ)⟩
  blocks := ![(occupied 1 100).encode, (freed 7 7).encode,
              (occupied 2 200).encode, (freed 9 9).encode]

/-- `Fin.find` does not reduce in the kernel, so we go through the characterization theorem
`firstFree?_eq_some_iff`. -/
example : leaf₁.firstFree? = some 1 :=
  Leaf.firstFree?_eq_some_iff.2 ⟨by decide +kernel, by decide +kernel⟩
example : leaf₁.occupancy = 2 := by decide +kernel
example : leaf₁.fpHits 2 = {2} := by decide +kernel
/-- The free block 1 has fingerprint 7, but a free block is never a fingerprint hit. -/
example : leaf₁.fpHits 7 = ∅ := by decide +kernel
example : leaf₁.fences.Covers 15 ∧ ¬ leaf₁.fences.Covers 20 := by decide +kernel

/-- Fig. 6a as a concrete run: two clients read block 1 (free, word `e`) and both try to
insert into it. The first CAS wins, the second fails, and memory reflects only the first. -/
example :
    let m : WordMem (Fin 4) := leaf₁.blocks
    let e := m 1
    let (old₁, m₁) := m.cas 1 e (occupied 3 300).encode
    let (old₂, m₂) := m₁.cas 1 e (occupied 4 400).encode
    old₁ = e ∧ old₂ ≠ e ∧ decode (m₂ 1) = occupied 3 300 := by
  decide +kernel

/-- The sequential spec on a short history. -/
example :
    (Spec.run [.insert 1 "a", .insert 1 "b", .read 1, .delete 1, .read 1]
      (Spec.KVMap.empty : Spec.KVMap ℕ String)).1 =
      [.done true, .done false, .value (some "a"), .done true, .value none] := by
  decide +kernel

end Faunus.Examples

end
