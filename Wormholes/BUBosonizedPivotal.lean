module

public import Wormholes.BUBosonizedDuality
public import Wormholes.BUPivotalStructures

/-!
# The pivotal structure induced by the symmetry of the bosonization

With s_{X_b,Y_b} from (9.7), the exchange of coev_X is ev_X†.
Consequently the pivotal structure induced by this symmetry on
the finite-dimensional objects is j_†.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 26000
set_option synthInstance.maxHeartbeats 80000

private theorem exchange_tensorSum {K : Type*} [Category* K] {J : ObjectProperty K}
    {A B C : J.FullSubcategory} {f : A ⟶ B} {g : B ⟶ C} {h : A ⟶ C}
    {a : A.obj ⟶ B.obj} {b : B.obj ⟶ C.obj} {c : A.obj ⟶ C.obj}
    (hf : f.hom = a) (hg : g.hom = b) (hh : h.hom = c) (hc : a ≫ b = c) :
    f ≫ g = h := by
  apply ObjectProperty.hom_ext J
  subst a b c
  exact hc

private theorem pivot_eq_of_coev {K : Type*} [Category* K] [MonoidalCategory K]
    [SymmetricCategory K] {A B D : K}
    (p : ExactPairing A B) (r : ExactPairing B A) (q : ExactPairing B D)
    (hu : p.coevaluation' ≫ (β_ A B).hom = r.coevaluation') :
    symmetricPivot p q = rightDualIso r q := by
  have ht := symmetricPivot_coev p q
  rw [← Category.assoc, hu] at ht
  exact Iso.ext (cancel_right_coev r _ _ (ht.trans (rightDualIso_coev r q).symm))

universe w

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (boundaryGeometry : boundaryOps.BoundaryGeometry) (sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds)

attribute [local irreducible] tensorMap dagger tensor barObject CBU.instCategory barMap
  SectorResolution.rightPairing SectorResolution.leftPairing finiteCoev finiteEvAdjoint bosonSwap

/-- The bosonized symmetry restricted to the finite full subcategory. -/
@[instance_reducible] def finiteBosonSymmetric :
    letI : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteMonoidal symmetricLaws boundaryGeometry
    SymmetricCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
  letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
    monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
  letI := finiteObjects_monoidal.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  letI := bosonSymmetric.{w} symmetricLaws boundaryGeometry sectors
  inferInstanceAs (SymmetricCategory (finiteObjects.{w} (partitionFunction := partitionFunction)
    (traceFolds := traceFolds) cylinders).FullSubcategory)

/-- Compare the right pairing exchanged by the bosonized symmetry with the next right pairing. -/
def bosonizedPivotal (X : CBUfd.{w} cylinders partitionFunction traceFolds) : X ≅ finiteBar symmetricLaws
    boundaryGeometry (finiteBar symmetricLaws boundaryGeometry X) := by
  let : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
    finiteMonoidal symmetricLaws boundaryGeometry
  let : RigidCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
    finiteRigid symmetricLaws boundaryGeometry
  let _ := finiteBosonSymmetric.{w} symmetricLaws boundaryGeometry sectors
  exact symmetricPivot (HasRightDual.exact (X := X))
    (HasRightDual.exact (X := finiteBar symmetricLaws boundaryGeometry X))

private theorem finiteBoson_braiding (X Y : CBUfd.{w} cylinders partitionFunction traceFolds) :
    letI : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteMonoidal symmetricLaws boundaryGeometry
    letI := finiteBosonSymmetric.{w} symmetricLaws boundaryGeometry sectors
    (β_ X Y).hom.hom = (bosonSwap symmetricLaws boundaryGeometry sectors X.obj Y.obj).hom := by
  exact congrArg (fun e => e.hom) (bosonSymmetric_braiding symmetricLaws boundaryGeometry sectors X.obj Y.obj)

private theorem finiteBoson_exchange (X : CBUfd.{w} cylinders partitionFunction traceFolds) :
    letI : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteMonoidal symmetricLaws boundaryGeometry
    letI : RigidCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteRigid symmetricLaws boundaryGeometry
    letI := finiteBosonSymmetric.{w} symmetricLaws boundaryGeometry sectors
    (HasRightDual.exact (X := X)).coevaluation' ≫ (β_ X (finiteBar symmetricLaws boundaryGeometry X)).hom =
      (HasLeftDual.exact (Y := X)).coevaluation' := by
  exact exchange_tensorSum (finite_right_coev symmetricLaws boundaryGeometry X)
    (finiteBoson_braiding symmetricLaws boundaryGeometry sectors X (finiteBar symmetricLaws boundaryGeometry X))
    (finite_left_coev symmetricLaws boundaryGeometry X) (bosonSwap_coev symmetricLaws boundaryGeometry sectors
      X.property)

/-- On finite objects the bosonized symmetric comparison agrees with the dagger comparison. -/
theorem bosonizedPivotal_eq_dagger (X : CBUfd.{w} cylinders partitionFunction traceFolds) :
    bosonizedPivotal symmetricLaws boundaryGeometry sectors X = daggerPivotal symmetricLaws boundaryGeometry
      X := by
  let : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
    finiteMonoidal symmetricLaws boundaryGeometry
  let : RigidCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
    finiteRigid symmetricLaws boundaryGeometry
  let _ := finiteBosonSymmetric.{w} symmetricLaws boundaryGeometry sectors
  exact pivot_eq_of_coev (HasRightDual.exact (X := X)) (HasLeftDual.exact (Y := X))
    (HasRightDual.exact (X := finiteBar symmetricLaws boundaryGeometry X))
      (finiteBoson_exchange symmetricLaws boundaryGeometry sectors X)

end Wormholes.TracePairingData.CBU
