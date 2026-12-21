module

public import Wormholes.BUCompletedDoubleComparison
public import Wormholes.BUBarDoubleImage

/-!
# The two pivotal comparisons on a spatial manifold A

On the image of A in 𝒞_BU the comparison from the dagger acts
by the boundary identification `boundaryOps.double A` with Ā̄. If this is
e ∘ θ_A, the comparison from the symmetry acts by e, since
θ_A² = 1. These statements concern bounded operators, so the
identity need not be Hilbert–Schmidt.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 45000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (boundaryGeometry : boundaryOps.BoundaryGeometry)
  {A B V A' B' V' : ProjectorImage bordisms partitionFunction traceFolds}
  {X Y W X' Y' W' : CBU.{w} bordisms partitionFunction traceFolds}


variable (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)

local notation "pᵍ" => symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue traceFolds

theorem geometricBarComponent_embedding (A : Obj) :
    (geometricBarComponent symmetricLaws boundaryGeometry.unitorLaws (embedding.{w}.obj (⟨A⟩ :
      CBUvN bordisms partitionFunction traceFolds))).val =
      BUSum.amplify.{w} (pᵍ (boundaryOps.double A)) := by
  rw [geometricBarSquare_val]
  change 𝟙 (BUSum.singleton.{w} (⟨A⟩ : CBUvN bordisms partitionFunction traceFolds)) ≫
    barSumUnitary symmetricLaws (BUSum.singleton.{w} (⟨A⟩ : CBUvN bordisms partitionFunction traceFolds)) = _
  rw [Category.id_comp]
  exact barSumUnitary_singleton symmetricLaws (⟨A⟩ : CBUvN bordisms partitionFunction traceFolds)

include boundaryGeometry in
private theorem twice_post (A : Obj) (e : boundaryOps.Iso A (kets.bar (kets.bar A)))
    (hDouble : boundaryOps.double A = boundaryOps.comp e (boundaryOps.twist A)) :
    pᵍ (boundaryOps.twist A) ≫ pᵍ (boundaryOps.double A) = pᵍ e := by
  rw [hDouble, symmetricLaws.ketBoundaryIsos.postArrow_comp partitionFunction symmetricLaws.glue traceFolds
    symmetricLaws.posts, ← Category.assoc,
    ← symmetricLaws.ketBoundaryIsos.postArrow_comp partitionFunction symmetricLaws.glue traceFolds
      symmetricLaws.posts, boundaryGeometry.twist_invol,
    symmetricLaws.ketBoundaryIsos.postArrow_ident partitionFunction symmetricLaws.glue traceFolds
      symmetricLaws.posts, Category.id_comp]

theorem symmetricBarComponent_embedding (A : Obj) (e : boundaryOps.Iso A (kets.bar (kets.bar A)))
    (hDouble : boundaryOps.double A = boundaryOps.comp e (boundaryOps.twist A)) :
    (symmetricBarComponent symmetricLaws boundaryGeometry sectors (embedding.{w}.obj (⟨A⟩ :
      CBUvN bordisms partitionFunction traceFolds))).val =
      BUSum.amplify.{w} (pᵍ e) := by
  rw [symmetricBarComponent, completedTwist_embedding, comp_val]
  refine (congrArg (fun t => (embedding.{w}.map (pᵍ (boundaryOps.twist A))).val ≫ t)
    (geometricBarComponent_embedding symmetricLaws boundaryGeometry A)).trans ?_
  exact (BUSum.embedding.{w}.map_comp (pᵍ (boundaryOps.twist A)) (pᵍ (boundaryOps.double A))).symm.trans
    (congrArg BUSum.embedding.map (twice_post symmetricLaws boundaryGeometry A e hDouble))

end Wormholes.TracePairingData.CBU
