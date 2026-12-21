module

public import Wormholes.BUIncomingState
public import Wormholes.BUDisjointIsometry
public import Wormholes.BUTensorUnitImage

/-!
# The image of disjoint union is the μ = ∅ summand

In the decomposition of ℋ_{B ⊔ Ā} in (7.58), the summand for
the Hartle–Hawking object (7.59) is the image of ℋ_B ⊗ ℋ_{Ā}. On a pure
tensor this is composition through ∅. Density gives the equality
of the two closed subspaces.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.CBU

open BoundaryOps

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (gluing : boundaryOps.Gluing) (ketBoundaryIsos : boundaryOps.KetBoundaryIsos) (unitorLaws :
    boundaryOps.UnitorLaws)
  (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds) {A B C : Obj}

include unitorLaws in
/-- Agreement on completed states, including limits of preparations. -/
theorem disjointIsometry_compose (x : bordisms.HSHom partitionFunction spatial.empty B)
    (y : bordisms.HSHom partitionFunction A spatial.empty) :
    disjointIsometry gluing ketBoundaryIsos partitionFunction B (kets.bar A)
      (HilbertTensor.pure (spatial.preparationUnitary partitionFunction B x)
        (incomingState ketBoundaryIsos partitionFunction A y)) =
    universalKetUnitary kets partitionFunction A B (compose partitionFunction traceFolds A spatial.empty B
      x y) := by
  induction x using (bordisms.homKernel partitionFunction spatial.empty B).induction_ket with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp
  | hadd a b ha hb => simp only [map_add, add_apply, ha, hb]
  | hsmul c a ha => simp only [map_smul, smul_apply, ha]
  | hket f =>
    induction y using (bordisms.homKernel partitionFunction A spatial.empty).induction_ket with
    | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | hzero => simp
    | hadd a b ha hb => simp only [map_add, ha, hb]
    | hsmul c a ha => simp only [map_smul, ha]
    | hket g =>
      rw [spatial.preparationUnitary_ket, incomingState_ket, disjointIsometry_ket,
        universalKetUnitary_pair_ket gluing ketBoundaryIsos unitorLaws, disjointFilling, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply]

include unitorLaws in
theorem disjointIsometry_range (A B : Obj) :
    (disjointIsometry gluing ketBoundaryIsos partitionFunction B (kets.bar A)).toLinearMap.range =
      ((universalKetUnitary kets partitionFunction A B).toLinearIsometry.comp
        (throughEmpty spatial partitionFunction traceFolds A B)).toLinearMap.range := by
  rw [HilbertTensor.range_eq_closedSpan, HilbertTensor.range_eq_closedSpan]
  congr 2
  ext z
  constructor
  · rintro ⟨x, y, rfl⟩
    obtain ⟨a, rfl⟩ := (spatial.preparationUnitary partitionFunction B).surjective x
    obtain ⟨b, rfl⟩ := (incomingState ketBoundaryIsos partitionFunction A).surjective y
    exact ⟨a, b, by rw [LinearIsometry.coe_comp, Function.comp_apply, throughEmpty_pure,
      disjointIsometry_compose gluing ketBoundaryIsos unitorLaws partitionFunction traceFolds]; rfl⟩
  · rintro ⟨x, y, rfl⟩
    refine ⟨spatial.preparationUnitary partitionFunction B x, incomingState ketBoundaryIsos partitionFunction
      A y, ?_⟩
    rw [LinearIsometry.coe_comp, Function.comp_apply, throughEmpty_pure, disjointIsometry_compose gluing
      ketBoundaryIsos unitorLaws partitionFunction traceFolds]
    rfl

variable {partitionFunction traceFolds} (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)

/-- A sector summand viewed in the original Hilbert space of fillings. -/
def geometricSummand (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)
    (kets : KetBordisms spatial disjointUnion cylinders)
    (A B : Obj) (i : sectors.Index) :
    overlapTensor.{w} sectors cylinders A B i →ₗᵢ[ℂ] (partitionFunction.kernel (disjointUnion.obj B
      (kets.bar A))).Hilbert :=
  (universalKetUnitary kets partitionFunction A B).toLinearIsometry.comp (overlapInclusion sectors cylinders
    A B i)

include unitorLaws in
/-- The precise image assertion following the two-sided decomposition. -/
theorem disjointIsometry_unitSector (A B : Obj) :
    (disjointIsometry gluing ketBoundaryIsos partitionFunction B (kets.bar A)).toLinearMap.range =
      (geometricSummand.{w} sectors kets A B (sectors.unitIndex spatial)).toLinearMap.range := by
  rw [disjointIsometry_range gluing ketBoundaryIsos unitorLaws partitionFunction traceFolds, geometricSummand]
  change (LinearMap.range ((universalKetUnitary kets partitionFunction A B).toLinearIsometry.toLinearMap.comp
      (throughEmpty spatial partitionFunction traceFolds A B).toLinearMap)) =
    LinearMap.range ((universalKetUnitary kets partitionFunction A B).toLinearIsometry.toLinearMap.comp
      (overlapInclusion.{w} sectors cylinders A B (sectors.unitIndex spatial)).toLinearMap)
  rw [LinearMap.range_comp, LinearMap.range_comp, unitSector_range]

end Wormholes.TracePairingData.CBU
