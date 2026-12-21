module

public import Wormholes.BUPivotalOnSpatialManifolds

/-!
# Testing equality of the induced operators on positive cylinders

For two boundary isomorphisms v,w : A ⟶ B it suffices to compare
the kets of v ∘ C_A(β) and w ∘ C_A(β) for every β > 0. This
determines their action in 𝒞_BU. It requires no assumption that
the action distinguishes v and w.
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


theorem postArrow_eq_of_cylinders {A B : Obj} {v w : boundaryOps.Iso A B}
    (hc : ∀ t, 0 < t → bordisms.ket partitionFunction (boundaryOps.post v (cylinders.cyl A t)) =
      bordisms.ket partitionFunction (boundaryOps.post w (cylinders.cyl A t))) :
    symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue traceFolds v =
      symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue traceFolds w := by
  apply Subtype.ext
  refine inBicommutant_ext_cyl partitionFunction traceFolds cylinders (symmetricLaws.ketBoundaryIsos.postArrow
    partitionFunction symmetricLaws.glue traceFolds v).property
    (symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue traceFolds w).property ?_
  intro t ht
  rw [symmetricLaws.ketBoundaryIsos.postArrow_val, symmetricLaws.ketBoundaryIsos.postArrow_val,
    symmetricLaws.ketBoundaryIsos.postFamily_ket,
    symmetricLaws.ketBoundaryIsos.postFamily_ket]
  exact hc t ht

theorem symmetricBarComponent_boundary_action (A : Obj) :
    (symmetricBarComponent symmetricLaws boundaryGeometry sectors (embedding.{w}.obj (⟨A⟩ :
      CBUvN bordisms partitionFunction traceFolds))).val =
      BUSum.amplify.{w} (pᵍ (boundaryOps.comp (boundaryOps.double A) (boundaryOps.twist A))) := by
  apply symmetricBarComponent_embedding symmetricLaws boundaryGeometry sectors A
  rw [boundaryGeometry.carrier.comp_assoc, boundaryGeometry.twist_invol, boundaryGeometry.carrier.comp_ident]

variable (A : Obj) (e : boundaryOps.Iso A (kets.bar (kets.bar A)))
  (hc : ∀ t, 0 < t →
    bordisms.ket partitionFunction (boundaryOps.post (boundaryOps.comp (boundaryOps.double A)
      (boundaryOps.twist A)) (cylinders.cyl A t)) =
      bordisms.ket partitionFunction (boundaryOps.post e (cylinders.cyl A t)))

include hc

theorem symmetricBarComponent_of_cylinders :
    (symmetricBarComponent symmetricLaws boundaryGeometry sectors (embedding.{w}.obj (⟨A⟩ :
      CBUvN bordisms partitionFunction traceFolds))).val =
      BUSum.amplify.{w} (pᵍ e) :=
  (symmetricBarComponent_boundary_action symmetricLaws boundaryGeometry sectors A).trans
    (congrArg BUSum.amplify (postArrow_eq_of_cylinders symmetricLaws hc))

theorem geometricBarComponent_of_cylinders :
    (geometricBarComponent symmetricLaws boundaryGeometry.unitorLaws (embedding.{w}.obj (⟨A⟩ :
      CBUvN bordisms partitionFunction traceFolds))).val =
      BUSum.amplify.{w} (pᵍ (boundaryOps.comp e (boundaryOps.twist A))) := by
  refine (geometricBarComponent_embedding symmetricLaws boundaryGeometry A).trans (congrArg BUSum.amplify ?_)
  rw [symmetricLaws.ketBoundaryIsos.postArrow_comp partitionFunction symmetricLaws.glue traceFolds
    symmetricLaws.posts, ← postArrow_eq_of_cylinders symmetricLaws hc,
    ← symmetricLaws.ketBoundaryIsos.postArrow_comp partitionFunction symmetricLaws.glue traceFolds
      symmetricLaws.posts, boundaryGeometry.carrier.comp_assoc, boundaryGeometry.twist_invol,
    boundaryGeometry.carrier.comp_ident]

end Wormholes.TracePairingData.CBU
