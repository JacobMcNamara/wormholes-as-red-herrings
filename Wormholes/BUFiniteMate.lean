module

public import Wormholes.BUFiniteTranspose
public import Wormholes.BUFiniteConjugateEquations
public import Wormholes.BUFullMate
public import Wormholes.BUCanonicalPair

/-!
# The actual left and right mates of finite morphisms

For the rigid structure of the full finite subcategory, both contravariant
maps are the original geometric conjugation of the adjoint.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 65000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (boundaryGeometry : boundaryOps.BoundaryGeometry)
  {A B V A' B' V' : ProjectorImage bordisms partitionFunction traceFolds}
  {X Y : CBUfd.{w} cylinders partitionFunction traceFolds}

open MonoidalCategory

attribute [local irreducible] CBU.instCategory tensor barObject tensorMap dagger barMap

attribute [local irreducible] SectorResolution.rightPairing SectorResolution.leftPairing
  SectorResolution.resolvedCoev SectorResolution.resolvedEvAdjoint

-- Compare the underlying maps before specializing the full subcategory.
-- This keeps the chosen pairing opaque throughout the comparison.
private theorem lift_coev {K : Type*} [Category* K] [MonoidalCategory K]
    {J : ObjectProperty K} [J.IsMonoidal] {A B : J.FullSubcategory}
    (p : ExactPairing A.obj B.obj) (v : 𝟙_ K ⟶ A.obj ⊗ B.obj)
    (h : p.coevaluation' = v) :
    (fullSubcategoryPairing J (X := A) (Y := B) p).coevaluation'.hom = v := h

private theorem lift_ev {K : Type*} [Category* K] [MonoidalCategory K]
    {J : ObjectProperty K} [J.IsMonoidal] {A B : J.FullSubcategory}
    (p : ExactPairing A.obj B.obj) (v : B.obj ⊗ A.obj ⟶ 𝟙_ K)
    (h : p.evaluation' = v) :
    (fullSubcategoryPairing J (X := A) (Y := B) p).evaluation'.hom = v := h

theorem finite_right_coev (X : CBUfd.{w} cylinders partitionFunction traceFolds) :
    letI : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteMonoidal symmetricLaws boundaryGeometry
    letI : RigidCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteRigid symmetricLaws boundaryGeometry
    (η_ X (Xᘁ)).hom = finiteCoev symmetricLaws boundaryGeometry.unitorLaws X.property := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
    monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
  let _ := finiteObjects_monoidal.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  let _ := finiteOccurrences (cylinders := cylinders) X.property
  let d := Classical.choice (atomic cylinders X.obj)
  unfold finiteCoev
  refine lift_coev (A := X) (B := finiteBar symmetricLaws boundaryGeometry X)
    (d.rightPairing symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
      boundaryGeometry.twistLaws) _ ?_
  exact SectorResolution.rightPairing_coev_eq symmetricLaws boundaryGeometry.carrier
    boundaryGeometry.unitorLaws boundaryGeometry.twistLaws d

theorem finite_right_ev (X : CBUfd.{w} cylinders partitionFunction traceFolds) :
    letI : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteMonoidal symmetricLaws boundaryGeometry
    letI : RigidCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteRigid symmetricLaws boundaryGeometry
    (ε_ X (Xᘁ)).hom = dagger (finiteEvAdjoint symmetricLaws boundaryGeometry.unitorLaws
      boundaryGeometry.twistLaws X.property) := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
    monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
  let _ := finiteObjects_monoidal.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  let _ := finiteOccurrences (cylinders := cylinders) X.property
  let d := Classical.choice (atomic cylinders X.obj)
  unfold finiteEvAdjoint
  refine lift_ev (A := X) (B := finiteBar symmetricLaws boundaryGeometry X)
    (d.rightPairing symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
      boundaryGeometry.twistLaws) _ ?_
  exact SectorResolution.rightPairing_ev_eq symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
    boundaryGeometry.twistLaws d

theorem finite_left_coev (X : CBUfd.{w} cylinders partitionFunction traceFolds) :
    letI : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteMonoidal symmetricLaws boundaryGeometry
    letI : RigidCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteRigid symmetricLaws boundaryGeometry
    (η_ (ᘁX) X).hom = finiteEvAdjoint symmetricLaws boundaryGeometry.unitorLaws boundaryGeometry.twistLaws
      X.property := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
    monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
  let _ := finiteObjects_monoidal.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  let _ := finiteOccurrences (cylinders := cylinders) X.property
  let d := Classical.choice (atomic cylinders X.obj)
  unfold finiteEvAdjoint
  refine lift_coev (A := finiteBar symmetricLaws boundaryGeometry X) (B := X)
    (d.leftPairing symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
      boundaryGeometry.twistLaws) _ ?_
  exact SectorResolution.leftPairing_coev_eq symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
    boundaryGeometry.twistLaws d

theorem finite_left_ev (X : CBUfd.{w} cylinders partitionFunction traceFolds) :
    letI : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteMonoidal symmetricLaws boundaryGeometry
    letI : RigidCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteRigid symmetricLaws boundaryGeometry
    (ε_ (ᘁX) X).hom = dagger (finiteCoev symmetricLaws boundaryGeometry.unitorLaws X.property) := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
    monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
  let _ := finiteObjects_monoidal.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  let _ := finiteOccurrences (cylinders := cylinders) X.property
  let d := Classical.choice (atomic cylinders X.obj)
  unfold finiteCoev
  refine lift_ev (A := finiteBar symmetricLaws boundaryGeometry X) (B := X)
    (d.leftPairing symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
      boundaryGeometry.twistLaws) _ ?_
  exact SectorResolution.leftPairing_ev_eq symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
    boundaryGeometry.twistLaws d

theorem finite_rightMate (f : X ⟶ Y) :
    letI : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteMonoidal symmetricLaws boundaryGeometry
    letI : RigidCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteRigid symmetricLaws boundaryGeometry
    rightAdjointMate f = finiteTranspose symmetricLaws boundaryGeometry f := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
    monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
  let _ := finiteObjects_monoidal.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  let : RigidCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
    finiteRigid symmetricLaws boundaryGeometry
  exact fullRightAdjointMate_of_coev_slide (finiteObjects cylinders) f (finiteTranspose symmetricLaws
    boundaryGeometry f)
    (finiteCoev symmetricLaws boundaryGeometry.unitorLaws X.property)
      (finiteCoev symmetricLaws boundaryGeometry.unitorLaws Y.property)
    (finite_right_coev symmetricLaws boundaryGeometry X) (finite_right_coev symmetricLaws boundaryGeometry Y)
    (finiteCoev_slide symmetricLaws boundaryGeometry.unitorLaws X.property Y.property f.hom)

theorem finite_leftMate (f : X ⟶ Y) :
    letI : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteMonoidal symmetricLaws boundaryGeometry
    letI : RigidCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteRigid symmetricLaws boundaryGeometry
    leftAdjointMate f = finiteTranspose symmetricLaws boundaryGeometry f := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
    monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
  let _ := finiteObjects_monoidal.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  let : RigidCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
    finiteRigid symmetricLaws boundaryGeometry
  exact fullLeftAdjointMate_of_coev_slide (finiteObjects cylinders) f (finiteTranspose symmetricLaws
    boundaryGeometry f)
    (finiteEvAdjoint symmetricLaws boundaryGeometry.unitorLaws boundaryGeometry.twistLaws X.property)
      (finiteEvAdjoint symmetricLaws boundaryGeometry.unitorLaws boundaryGeometry.twistLaws Y.property)
    (finite_left_coev symmetricLaws boundaryGeometry X) (finite_left_coev symmetricLaws boundaryGeometry Y)
    (finiteEvAdjoint_slide symmetricLaws boundaryGeometry.unitorLaws boundaryGeometry.twistLaws X.property
      Y.property f.hom)

end Wormholes.TracePairingData.CBU
