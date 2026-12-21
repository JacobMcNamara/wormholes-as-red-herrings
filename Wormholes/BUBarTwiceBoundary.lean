module

public import Wormholes.BUPostDoubleAction

/-!
# Double conjugation of a boundary in the baby universe category

Conjugating a boundary object twice gives the embedding of the
double conjugate of the boundary. The proof uses the fact that the
identity projection is fixed by conjugation. The resulting unitary
isomorphism identifies the *targets* of the maps for both pivotal
structures. No identification of a boundary with its double
conjugate is needed in this step.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (boundaryGeometry : boundaryOps.BoundaryGeometry)
  (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)

local notation "d[" A "]" => (⟨A⟩ : CBUvN bordisms partitionFunction traceFolds)
local notation "conjugateObj" => barObject symmetricLaws boundaryGeometry.unitorLaws
local notation "pᵍ" => symmetricLaws.ketBoundaryIsos.postArrow partitionFunction symmetricLaws.glue traceFolds

private theorem transport_unitary {X Y : CBU.{w} bordisms partitionFunction traceFolds} (h : X = Y) :
    (eqToIso h).inv = dagger (eqToIso h).hom := by
  subst Y
  simp

private theorem transport_hom {X Y V : CBU.{w} bordisms partitionFunction traceFolds} (h : X = Y)
    (f : V ⟶ X) (g : V ⟶ Y) (hv : HEq f g) :
    f ≫ (eqToIso h).hom = g := by
  subst Y
  simpa using eq_of_heq hv

/-- The conjugate of an embedded boundary has identity support on the
singleton labelled by the conjugate boundary. -/
theorem barObject_embedding (A : Obj) :
    conjugateObj (embedding.{w}.obj d[A]) = embedding.{w}.obj d[kets.bar A] :=
  eq_ofSum_of_identity (conjugateObj (embedding.{w}.obj d[A]))
    (barSumMap_id symmetricLaws boundaryGeometry.unitorLaws (BUSum.singleton.{w} d[A]))

theorem barObject_twice_embedding (A : Obj) :
    conjugateObj (conjugateObj (embedding.{w}.obj d[A])) = embedding.{w}.obj d[kets.bar (kets.bar A)] :=
  (congrArg (barObject symmetricLaws boundaryGeometry.unitorLaws) (barObject_embedding.{w} symmetricLaws
    boundaryGeometry partitionFunction traceFolds A)).trans
    (barObject_embedding symmetricLaws boundaryGeometry partitionFunction traceFolds (kets.bar A))

/-- Retarget double conjugation to the embedded double boundary by
identity support alone. This does not identify the boundary with its double. -/
def barTwiceEmbeddingIso (A : Obj) :
    conjugateObj (conjugateObj (embedding.{w}.obj d[A])) ≅ embedding.{w}.obj d[kets.bar (kets.bar A)] :=
  eqToIso (barObject_twice_embedding symmetricLaws boundaryGeometry partitionFunction traceFolds A)

set_option maxHeartbeats 92000

theorem barTwiceEmbeddingIso_unitary (A : Obj) :
    (barTwiceEmbeddingIso.{w} symmetricLaws boundaryGeometry partitionFunction traceFolds A).inv =
      dagger (barTwiceEmbeddingIso.{w} symmetricLaws boundaryGeometry partitionFunction traceFolds A).hom :=
  transport_unitary partitionFunction traceFolds (barObject_twice_embedding symmetricLaws boundaryGeometry
    partitionFunction traceFolds A)

attribute [local irreducible] BUSum.instCategory

private theorem retarget_boundary {A : Obj}
    (f : embedding.{w}.obj d[A] ⟶ conjugateObj (conjugateObj (embedding.obj d[A])))
    (g : d[A] ⟶ d[kets.bar (kets.bar A)]) (hv : f.val = BUSum.amplify.{w} g) :
    HEq f (embedding.{w}.map g) :=
  heq_of_val_heq rfl (barObject_twice_embedding symmetricLaws boundaryGeometry partitionFunction traceFolds
    A) f (embedding.map g)
    (heq_of_eq hv)

/-- The dagger comparison on an embedded boundary realizes the given
double identification as an actual arrow of the completion. -/
theorem geometricBarComponent_boundary (A : Obj) :
    geometricBarComponent symmetricLaws boundaryGeometry.unitorLaws (embedding.{w}.obj d[A]) ≫
      (barTwiceEmbeddingIso symmetricLaws boundaryGeometry partitionFunction traceFolds A).hom =
        embedding.map (pᵍ (boundaryOps.double A)) :=
  transport_hom partitionFunction traceFolds (barObject_twice_embedding.{w} symmetricLaws boundaryGeometry
    partitionFunction traceFolds A)
    (geometricBarComponent symmetricLaws boundaryGeometry.unitorLaws (embedding.obj d[A]))
    (embedding.map (pᵍ (boundaryOps.double A))) (retarget_boundary symmetricLaws boundaryGeometry
      partitionFunction traceFolds _ _
      (geometricBarComponent_embedding symmetricLaws boundaryGeometry A))

variable {partitionFunction traceFolds} (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)

/-- Retargeting the symmetric comparison in the same way leaves one twist. -/
theorem symmetricBarComponent_boundary (A : Obj) :
    symmetricBarComponent symmetricLaws boundaryGeometry sectors (embedding.{w}.obj d[A]) ≫
      (barTwiceEmbeddingIso symmetricLaws boundaryGeometry partitionFunction traceFolds A).hom =
        embedding.map (pᵍ (boundaryOps.comp (boundaryOps.double A) (boundaryOps.twist A))) :=
  transport_hom partitionFunction traceFolds (barObject_twice_embedding.{w} symmetricLaws boundaryGeometry
    partitionFunction traceFolds A)
    (symmetricBarComponent symmetricLaws boundaryGeometry sectors (embedding.obj d[A]))
    (embedding.map (pᵍ (boundaryOps.comp (boundaryOps.double A) (boundaryOps.twist A))))
    (retarget_boundary symmetricLaws boundaryGeometry partitionFunction traceFolds _ _
      (symmetricBarComponent_boundary_action symmetricLaws boundaryGeometry sectors A))

attribute [local irreducible] embedding

theorem symmetricBarSquare_boundary (A : Obj) :
    (symmetricBarSquare symmetricLaws boundaryGeometry sectors).hom.app (embedding.{w}.obj d[A]) ≫
      (barTwiceEmbeddingIso symmetricLaws boundaryGeometry partitionFunction traceFolds A).hom =
        embedding.map (pᵍ (boundaryOps.comp (boundaryOps.double A) (boundaryOps.twist A))) :=
  (congrArg (fun k => k ≫ (barTwiceEmbeddingIso.{w} symmetricLaws boundaryGeometry partitionFunction traceFolds
    A).hom)
    (symmetricBarComponent_eq symmetricLaws boundaryGeometry sectors (embedding.{w}.obj d[A])).symm).trans
    (symmetricBarComponent_boundary symmetricLaws boundaryGeometry sectors A)

end Wormholes.TracePairingData.CBU
