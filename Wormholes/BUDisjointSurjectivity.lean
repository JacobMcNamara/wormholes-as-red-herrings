module

public import Wormholes.BUDisjointComparison
public import Wormholes.BUOverlapTrivial

/-!
# When is ℋ_B ⊗ ℋ_{Ā} → ℋ_{B ⊔ Ā} surjective?

The disjoint union maps for all pairs (B, Ā) are surjective if and
only if ∅ is the only μ-sector up to isomorphism. With these pairs
one can prove the criterion before identifying Ā̄ with A.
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

variable {partitionFunction traceFolds} (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)

include unitorLaws sectors in
theorem disjointIsometry_surjective_iff (A B : Obj) :
    Function.Surjective (disjointIsometry gluing ketBoundaryIsos partitionFunction B (kets.bar A)) ↔
      Function.Surjective (overlapInclusion.{w} sectors cylinders A B (sectors.unitIndex spatial)) := by
  have he : Function.Surjective (disjointIsometry gluing ketBoundaryIsos partitionFunction B (kets.bar A)) ↔
      Function.Surjective (geometricSummand.{w} sectors kets A B (sectors.unitIndex spatial)) := by
    change Function.Surjective (disjointIsometry gluing ketBoundaryIsos partitionFunction B
      (kets.bar A)).toLinearMap ↔
      Function.Surjective (geometricSummand.{w} sectors kets A B (sectors.unitIndex spatial)).toLinearMap
    rw [← LinearMap.range_eq_top, ← LinearMap.range_eq_top, disjointIsometry_unitSector.{w} gluing
      ketBoundaryIsos unitorLaws sectors]
  rw [he]
  constructor
  · intro h z
    obtain ⟨t, ht⟩ := h (universalKetUnitary kets partitionFunction A B z)
    exact ⟨t, (universalKetUnitary kets partitionFunction A B).injective ht⟩
  · intro h
    exact (universalKetUnitary kets partitionFunction A B).surjective.comp h

include unitorLaws in
theorem ketTensor_surjective_iff_single_sector :
    (∀ A B, Function.Surjective (disjointIsometry gluing ketBoundaryIsos partitionFunction B (kets.bar A))) ↔
      Subsingleton sectors.Index := by
  simp only [disjointIsometry_surjective_iff.{0} gluing ketBoundaryIsos unitorLaws sectors]
  exact overlapInclusion_surjective_iff.{0} sectors cylinders (sectors.unitIndex spatial)

end Wormholes.TracePairingData.CBU
