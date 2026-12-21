module

public import Wormholes.IntervalGramFactorization
public import Wormholes.IntervalBoundaryMaps

/-!
# Reflection positivity on the complete interval bordism system
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalModel

open SignModel IntervalDiagram TracePairingData
open scoped Classical

/-- Choose a vector of real signs giving the Gram form, or the empty
vector if no filling exists. -/
def phase (A : SignedPoints) : sys.reflection.Filling A → ℤ :=
  Classical.choose (gram_rank (α := A.pt))

theorem overlap (A : SignedPoints) (f g : sys.reflection.Filling A) :
    Circles.ζ (sys.reflection.overlap f g) = (phase A f : ℂ) * phase A g := by
  rw [Circles.ζ_apply, ← Int.cast_mul]
  exact congrArg (Int.cast (R := ℂ)) ((gram_rank (α := A.pt)).choose_spec f g)

theorem gram_eq (A : SignedPoints) (c : sys.reflection.Filling A →₀ ℂ) :
    (c.sum fun f a => c.sum fun g b =>
      star a * b * Circles.ζ (sys.reflection.overlap f g)) =
      star (c.sum fun f a => a * phase A f) * (c.sum fun f a => a * phase A f) := by
  simp only [Finsupp.sum, star_sum, Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
  rw [overlap,star_mul,star_intCast]
  ring

/-- Reflection uses precisely the same composition and dagger as the
bordism system, including arbitrary extra closed components. -/
def partition : PartitionFunction sys.reflection where
  ζ := Circles.ζ
  continuous_ζ := continuous_of_discreteTopology
  reflectionPositive := by
    intro A c
    change 0 ≤ (c.sum fun f a => c.sum fun g b =>
      star a * b * Circles.ζ (sys.reflection.overlap f g)).re
    rw [gram_eq, mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_nonneg _

theorem values :
    partition.ζ (sys.bordismTrace (IntervalDiagram.ident SignedPoints.single.pt :
      sys.Hom SignedPoints.single SignedPoints.single)) = 1 ∧
    partition.ζ (sys.bordismTrace (ops.post (ops.twist SignedPoints.single)
      (IntervalDiagram.ident SignedPoints.single.pt : sys.Hom SignedPoints.single SignedPoints.single))) = -1 := by
  rw [thermal_point,periodic_point]
  exact ⟨Circles.antiperiodic,Circles.periodic⟩

end Wormholes.PinPair.IntervalModel
