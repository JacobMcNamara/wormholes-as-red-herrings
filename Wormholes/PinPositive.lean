module

public import Wormholes.PinOverlap

/-!
# All five partition-function axioms for the finite pairing model
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

/-- The Gram quadratic form of any finite linear combination is an
absolute square. Multiple separately closed circles are allowed in
each preparation. -/
theorem gram_eq (B : Boundary) (c : B.Filling →₀ ℂ) :
    (c.sum fun f a => c.sum fun g b =>
      star a * b * Circles.ζ (B.overlap f g)) =
      star (c.sum fun f a => a * B.sign f) * (c.sum fun f a => a * B.sign f) := by
  simp only [Finsupp.sum, star_sum, Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
  rw [Circles.ζ_apply, B.factor, Int.cast_mul, star_mul, star_intCast]
  ring

theorem gram_nonneg (B : Boundary) (c : B.Filling →₀ ℂ) :
    0 ≤ (c.sum fun f a => c.sum fun g b =>
      star a * b * Circles.ζ (B.overlap f g)).re := by
  rw [gram_eq]
  let z : ℂ := c.sum fun f a => a * B.sign f
  change 0 ≤ (star z * z).re
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

/-- This is the reflection interface of the finite pairing model.
Its geometric comparison with smooth pin bordisms is a separate question. -/
def partition : PartitionFunction reflection where
  ζ := Circles.ζ
  continuous_ζ := continuous_of_discreteTopology
  reflectionPositive := gram_nonneg

theorem values :
    partition.ζ (Circles.single (-1)) = 1 ∧
    partition.ζ (Circles.single 1) = -1 :=
  ⟨Circles.antiperiodic, Circles.periodic⟩

end Wormholes.PinPair
