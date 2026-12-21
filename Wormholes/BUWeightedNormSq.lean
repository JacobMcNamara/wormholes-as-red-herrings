module

public import Wormholes.BUSectorWeight
public import Wormholes.BUParsevalNorm

/-!
# Computing tr(f†f) from a decomposition into μ-sectors

For iₐ ∶ μₐ → X as in (7.55), the expression below is
∑ₐ d_{μₐ} ‖f ∘ iₐ‖². Expanding in a decomposition of Y as well gives
the matrix formula. A nonzero entry connects isomorphic sectors,
so the two dimensions agree. This proves the formula for f† and
independence of the decomposition. The sum may be infinite.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped ENNReal

namespace Wormholes.TracePairingData.CBU.SectorResolution

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y : CBU.{w} bordisms partitionFunction traceFolds} (cylinders : bordisms.CylinderSemigroup)
    (d : SectorResolution X)

/-- The weighted sum ∑ₐ d_{μₐ} ‖f ∘ iₐ‖² for a specified decomposition.
`positiveTrace_square` proves that it equals tr(f†f). -/
def weightedNormSq (f : X ⟶ Y) : ℝ≥0∞ :=
  ∑' i : d.occurrences, d.sectorDimension cylinders i * ‖i.val.inclusion ≫ f‖ₑ ^ 2

theorem weightedNormSq_matrix (e : SectorResolution Y) (f : X ⟶ Y) :
    d.weightedNormSq cylinders f = ∑' i : d.occurrences, ∑' j : e.occurrences,
      d.sectorDimension cylinders i * ‖(i.val.inclusion ≫ f) ≫ dagger j.val.inclusion‖ₑ ^ 2 := by
  unfold weightedNormSq
  apply tsum_congr
  intro i
  rw [ENNReal.tsum_mul_left, parseval_norm (d.sector cylinders i)]

/-- The weighted trace of the source square equals that of the target
square for any two sector resolutions. -/
theorem weightedNormSq_dagger (e : SectorResolution Y) (f : X ⟶ Y) :
    d.weightedNormSq cylinders f = e.weightedNormSq cylinders (dagger f) := by
  rw [weightedNormSq_matrix cylinders d e, weightedNormSq_matrix cylinders e d, tsum_comm]
  apply tsum_congr
  intro j
  apply tsum_congr
  intro i
  have hadj : (j.val.inclusion ≫ dagger f) ≫ dagger i.val.inclusion =
      dagger ((i.val.inclusion ≫ f) ≫ dagger j.val.inclusion) := by
    rw [dagger_comp, dagger_dagger, dagger_comp, Category.assoc]
  rw [hadj, ← ofReal_norm (dagger _), dagger_norm, ofReal_norm]
  by_cases h : (i.val.inclusion ≫ f) ≫ dagger j.val.inclusion = 0
  · simp only [h, eNorm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
  · rw [sectorDimension, sectorDimension, CBU.dimension_eq_of_nonzero cylinders i.val.minimal j.val.minimal _ h]

theorem weightedNormSq_independent (d' : SectorResolution X) (f : X ⟶ Y) :
    d.weightedNormSq cylinders f = d'.weightedNormSq cylinders f := by
  obtain ⟨e⟩ := atomic cylinders Y
  exact (d.weightedNormSq_dagger cylinders e f).trans (d'.weightedNormSq_dagger cylinders e f).symm

end Wormholes.TracePairingData.CBU.SectorResolution
