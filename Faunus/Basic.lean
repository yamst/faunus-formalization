module

public import Mathlib.Order.WithBot

/-!
# Global parameters and shared notions

* `Params`: the tunable constants of a Faunus deployment: leaf capacity `C` and the split
  and release watermarks (§3.1, §3.3).
* `Fences`: the key range of a tree node, given by its fence keys (§3.1).
-/

@[expose] public section

namespace Faunus

/-- Deployment parameters.

* `C` is the number of KV-blocks in each leaf (typically 32 or 64, §3.1). Internal nodes
  have at most `C` children.
* A leaf is split when its occupancy exceeds `upper`, and released (merged away) when its
  occupancy drops below `lower` (§3.3, "watermarks"). The paper's example values are
  0.8·C and 0. Watermarks affect only performance, never correctness. -/
structure Params where
  C : ℕ
  C_pos : 0 < C
  upper : ℕ
  lower : ℕ
  upper_le : upper ≤ C
  lower_le_upper : lower ≤ upper

/-- The fence keys of a node: it is responsible for every key `k` with `low ≤ k < high`.
`⊥` and `⊤` stand for an unbounded side, as on the leftmost and rightmost nodes of a level. -/
structure Fences (K : Type) where
  low : WithBot K
  high : WithTop K
  deriving DecidableEq

namespace Fences

variable {K : Type} [LinearOrder K]

/-- The node with these fences covers key `k`. -/
def Covers (f : Fences K) (k : K) : Prop := f.low ≤ (k : WithBot K) ∧ (k : WithTop K) < f.high

instance (f : Fences K) (k : K) : Decidable (f.Covers k) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The fences of the root's level: everything is covered. -/
def univ : Fences K := ⟨⊥, ⊤⟩

@[simp] theorem covers_univ (k : K) : (univ : Fences K).Covers k :=
  ⟨bot_le, WithTop.coe_lt_top k⟩

end Fences

end Faunus

end
