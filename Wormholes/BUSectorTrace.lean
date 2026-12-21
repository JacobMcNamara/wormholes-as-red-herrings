module

public import Wormholes.BUWeightedNormSq
public import Wormholes.BUSimpleTensorUnit

/-!
# The dimension d_μ = tr(1_μ) and the tensor unit

For a simple object μ each isometric copy has the same dimension.
Parseval applied to 1_μ gives the sum of the squared coefficients
as one, so the weighted sum is d_μ. For the tensor unit ∅ the identity
is represented by |∅⟩ and d_∅ = 1.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped ENNReal

namespace Wormholes.TracePairingData.CBU.SectorResolution

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  (cylinders : bordisms.CylinderSemigroup)

/-- The squared Hilbert–Schmidt norm of 1_μ is d_μ (7.62). -/
theorem weightedNormSq_id_sector {A : ProjectorImage bordisms partitionFunction traceFolds} (h : A.IsMinimal)
    (d : SectorResolution (ofProjector.{w} A)) :
    d.weightedNormSq cylinders (𝟙 (ofProjector A)) = ENNReal.ofReal (A.dimension cylinders h) := by
  have hs := sector_of_minimal.{w} cylinders A h
  have hp := d.parseval_norm hs (𝟙 (ofProjector A))
  rw [← ofReal_norm (𝟙 _), hs.id_norm, ENNReal.ofReal_one, one_pow] at hp
  calc
    _ = ENNReal.ofReal (A.dimension cylinders h) *
        ∑' i : d.occurrences, ‖𝟙 (ofProjector A) ≫ dagger i.val.inclusion‖ₑ ^ 2 := by
      rw [weightedNormSq, ← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro i
      have hi : i.val.inclusion ≠ 0 := by
        intro hz
        have he := i.val.enorm_ι cylinders
        rw [hz, eNorm_zero] at he
        exact zero_ne_one he
      rw [Category.comp_id, Category.id_comp, ← ofReal_norm (dagger _), dagger_norm,
        ofReal_norm, sectorDimension, CBU.dimension_eq_of_nonzero cylinders i.val.minimal h i.val.inclusion hi]
    _ = _ := by rw [hp, mul_one]

/-- The normalization at ∅ gives d_∅ = 1 for the Hartle–Hawking object. -/
theorem weightedNormSq_id_unit (spatial : bordisms.SpatialData) (partitionFunction :
    PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)
    (d : SectorResolution (tensorUnit.{w} spatial partitionFunction traceFolds)) : d.weightedNormSq cylinders
      (𝟙 _) = 1 := by
  revert d
  rw [← prepared_empty_eq_tensorUnit]
  intro d
  have hv : regularL partitionFunction traceFolds (spatial.emptyKet partitionFunction) =
    (identityProjector partitionFunction traceFolds spatial.empty).projector := by
    funext A
    apply ContinuousLinearMap.ext
    exact spatial.unit_left partitionFunction traceFolds
  refine (weightedNormSq_id_sector cylinders (spatial.empty_isMinimal partitionFunction traceFolds) d).trans ?_
  rw [ProjectorImage.dimension_eq cylinders _ _ _ hv]
  change ENNReal.ofReal (‖spatial.emptyKet partitionFunction‖ ^ 2) = 1
  rw [spatial.emptyKet_norm, one_pow, ENNReal.ofReal_one]

end Wormholes.TracePairingData.CBU.SectorResolution
