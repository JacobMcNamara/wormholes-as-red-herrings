module

public import Wormholes.SignSystem

/-!
# Reflection positivity of the signed scalar system

The amplitude is the usual inclusion of an integer unit into the complex
numbers. Every Gram quadratic form is the absolute square of a single
weighted sum of filling signs.
-/

@[expose] public noncomputable section

namespace Wormholes.SignModel

/-- The natural complex-valued character of the two integer units. -/
def signAmplitude : ℤˣ →⋆* ℂ where
  toFun x := ((x : ℤ) : ℂ)
  map_one' := by simp
  map_mul' x y := by simp
  map_star' x := by simp [Arrow.star_val]

@[simp]
theorem signAmplitude_apply (x : ℤˣ) : signAmplitude x = ((x : ℤ) : ℂ) := rfl

/-- The Gram form factors through the signed scalar of each filling. -/
theorem partition_gram (A : SignedPoints) (c : sys.reflection.Filling A →₀ ℂ) :
    (c.sum fun f a => c.sum fun g b =>
      star a * b * signAmplitude (sys.reflection.overlap f g)) =
      star (c.sum fun f a => a * ((f.val : ℤ) : ℂ)) *
        (c.sum fun f a => a * ((f.val : ℤ) : ℂ)) := by
  simp only [Finsupp.sum, star_sum, Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
  change star (c f) * c g * (((f.val * g.val : ℤˣ) : ℤ) : ℂ) = _
  simp only [Units.val_mul, Int.cast_mul, star_mul, star_intCast]
  ring

/-- Reflection positivity follows from the nonnegative complex norm square. -/
theorem partition_gram_nonneg (A : SignedPoints) (c : sys.reflection.Filling A →₀ ℂ) :
    0 ≤ (c.sum fun f a => c.sum fun g b =>
      star a * b * signAmplitude (sys.reflection.overlap f g)).re := by
  rw [partition_gram]
  let z : ℂ := c.sum fun f a => a * ((f.val : ℤ) : ℂ)
  change 0 ≤ (star z * z).re
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

/-- The partition function of the abstract signed scalar bordism system. -/
def partition : PartitionFunction sys.reflection where
  ζ := signAmplitude
  continuous_ζ := continuous_of_discreteTopology
  reflectionPositive := partition_gram_nonneg

@[simp]
theorem partition_apply (x : ℤˣ) : partition.ζ x = ((x : ℤ) : ℂ) := rfl

end Wormholes.SignModel
