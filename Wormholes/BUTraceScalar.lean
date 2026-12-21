module

public import Wormholes.BUCategoricalDimension

/-!
# Nonnegative scalar multiples and the positive trace

A positive endomorphism of a sector is a nonnegative real multiple
of its identity. The extended trace is homogeneous on the positive
cone, including on objects of infinite dimension.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped ENNReal

namespace Wormholes.TracePairingData.CBU

open scoped EndOrder

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X : CBU.{w} bordisms partitionFunction traceFolds}

/-- On a sector the scalar of a positive endomorphism is a squared norm. -/
theorem IsSector.nonneg_scalar (h : IsSector X) {f : X ⟶ X} (hf : 0 ≤ End.of f) :
    ∃ c : ℝ, 0 ≤ c ∧ f = (c : ℂ) • 𝟙 X := by
  obtain ⟨a, rfl⟩ := exists_square_of_nonneg hf
  refine ⟨‖a‖ ^ 2, sq_nonneg _, ?_⟩
  rw [sectorGram_spec h a a, sectorGram_self]

variable (cylinders : bordisms.CylinderSemigroup) (c : ℝ) (hc : 0 ≤ c)

include hc in
theorem positiveTrace_smul {f : X ⟶ X} (hf : 0 ≤ End.of f) :
    positiveTrace cylinders ((c : ℂ) • f) = ENNReal.ofReal c * positiveTrace cylinders f := by
  obtain ⟨a, rfl⟩ := exists_square_of_nonneg hf
  unfold positiveTrace SectorResolution.diagonalTrace
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro i
  rw [map_smul, smul_eq_mul, sectorCoeff_square, ← Complex.ofReal_mul,
    Complex.ofReal_re, Complex.ofReal_re, ENNReal.ofReal_mul hc, mul_left_comm]

include hc in
theorem positiveTrace_smul_id (X : CBU.{w} bordisms partitionFunction traceFolds) :
    positiveTrace cylinders ((c : ℂ) • 𝟙 X) = ENNReal.ofReal c * dimension cylinders X :=
  positiveTrace_smul cylinders c hc (f := 𝟙 X) (show 0 ≤ (1 : End X) from zero_le_one)

end Wormholes.TracePairingData.CBU
