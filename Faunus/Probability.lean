module

public import Mathlib.Probability.Distributions.Uniform

/-!
# Random refills: the collision probability (§4.1, §4.2)

The system model replaces Faunus's random refills by a *freshness oracle*: every refill tag
and pointer is new (`Faunus.Sys.State.next`). This file bounds the probability that real
randomness violates that assumption.

When a block is freed (by delete, §3.2, or by an SMO, §4.2), its fingerprint and pointer
fields, 62 bits in all, are overwritten with a uniformly random value. A client that read the
block earlier still holds the old content `w` and may later CAS against it. That CAS
succeeds spuriously only if the random refill equals `w`. More generally, if `n` clients hold
stale expectations `S` (`|S| = n`), the refill collides with one of them with probability
exactly `n / 2^62` (`refill_collision`). With `n = 1` this is the paper's "the RDMA_CAS
operation … fails with high probability (1 − 2^-62)" (§4.2), `refill_collision_single`.
-/

@[expose] public section

namespace Faunus.Probability

open MeasureTheory

/-- Number of random bits in a refill: the 64-bit block minus the free and lock bits. -/
abbrev refillBits : ℕ := 62

/-- A refill value. -/
abbrev Refill (b : ℕ) := Fin (2 ^ b)

/-- The uniform distribution of a `b`-bit refill. -/
noncomputable def uniformRefill (b : ℕ) : Measure (Refill b) :=
  Measure.uniformOfFinset Finset.univ

/-- The refill lands in a set `S` of stale values with probability `|S| / 2^b`. -/
theorem refill_collision (b : ℕ) (S : Finset (Refill b)) :
    uniformRefill b (S : Set (Refill b)) = S.card / 2 ^ b := by
  rw [uniformRefill, Measure.uniformOfFinset_apply]
  simp

/-- **§4.2.** A stale CAS against one specific old value succeeds spuriously with
probability `2^-62`. -/
theorem refill_collision_single (w : Refill refillBits) :
    uniformRefill refillBits {w} = 1 / 2 ^ 62 := by
  have := refill_collision refillBits {w}
  simpa using this

/-- A refill facing at most `n` stale values collides with probability at most `n / 2^b`.
(For `m` refills, the union bound then gives at most `m · n / 2^b`. That step is not
formalized here.) -/
theorem refill_collision_le (b n : ℕ) (S : Finset (Refill b)) (hS : S.card ≤ n) :
    uniformRefill b (S : Set (Refill b)) ≤ n / 2 ^ b := by
  rw [refill_collision]
  gcongr

end Faunus.Probability

end
