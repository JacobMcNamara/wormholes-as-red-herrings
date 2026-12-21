module

public import Wormholes.BUUnitaryTensorDual
public import Wormholes.BUUnitaryUnitDual
public import Wormholes.BUFiniteDagger
public import Wormholes.BUFiniteMate

/-!
# Agreement of the left and right dual tensor comparisons

On the finite subcategory the two dual functors have the same chosen
objects and maps. Their tensor and unit comparisons coincide because
the right evaluation is the adjoint of the left coevaluation, even after tensoring.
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

attribute [local irreducible] tensorMap dagger tensor barObject CBU.instCategory


attribute [local irreducible] SectorResolution.rightPairing SectorResolution.leftPairing
  SectorResolution.resolvedCoev SectorResolution.resolvedEvAdjoint

theorem finite_ev_adjoint (X : CBUfd.{w} cylinders partitionFunction traceFolds) :
    letI : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteMonoidal symmetricLaws boundaryGeometry
    letI : RigidCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteRigid symmetricLaws boundaryGeometry
    finiteDagger (ε_ X (Xᘁ)) = η_ (ᘁX) X := by
  let : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
    finiteMonoidal symmetricLaws boundaryGeometry
  let : RigidCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
    finiteRigid symmetricLaws boundaryGeometry
  apply ObjectProperty.hom_ext
  exact (congrArg dagger (finite_right_ev symmetricLaws boundaryGeometry X)).trans
    ((dagger_dagger _).trans (finite_left_coev symmetricLaws boundaryGeometry X).symm)

theorem finite_dualTensorIso_eq (X Y : CBUfd.{w} cylinders partitionFunction traceFolds) :
    letI : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteMonoidal symmetricLaws boundaryGeometry
    letI : RigidCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteRigid symmetricLaws boundaryGeometry
    rightDualTensorIso X Y = leftDualTensorIso X Y := by
  let : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
    finiteMonoidal symmetricLaws boundaryGeometry
  let : RigidCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
    finiteRigid symmetricLaws boundaryGeometry
  exact (finiteMonoidalDagger symmetricLaws boundaryGeometry).dualTensor_eq
    (HasRightDual.exact (X := X)) (HasRightDual.exact (X := Y))
    (HasRightDual.exact (X := X ⊗ Y))
    (HasLeftDual.exact (Y := X)) (HasLeftDual.exact (Y := Y))
    (HasLeftDual.exact (Y := X ⊗ Y))
    (finite_ev_adjoint symmetricLaws boundaryGeometry X) (finite_ev_adjoint symmetricLaws boundaryGeometry Y)
    (finite_ev_adjoint symmetricLaws boundaryGeometry (X ⊗ Y))
    (ObjectProperty.hom_ext _ (finite_rightDualTensor_unitary symmetricLaws boundaryGeometry X Y))

theorem finite_dualUnitIso_eq (partitionFunction : PartitionFunction reflection) (traceFolds :
    bordisms.TraceFolds) :
    letI : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteMonoidal symmetricLaws boundaryGeometry
    letI : RigidCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteRigid symmetricLaws boundaryGeometry
    let p := @HasRightDual.exact (CBUfd.{w} cylinders partitionFunction traceFolds) _ _ _
      (RightRigidCategory.rightDual (𝟙_ (CBUfd.{w} cylinders partitionFunction traceFolds)))
    let q := @HasLeftDual.exact (CBUfd.{w} cylinders partitionFunction traceFolds) _ _ _
      (LeftRigidCategory.leftDual (𝟙_ (CBUfd.{w} cylinders partitionFunction traceFolds)))
    rightDualIso p exactPairingUnit = leftDualIso q exactPairingUnit := by
  let : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
    finiteMonoidal symmetricLaws boundaryGeometry
  let : RigidCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
    finiteRigid symmetricLaws boundaryGeometry
  let I := 𝟙_ (CBUfd.{w} cylinders partitionFunction traceFolds)
  exact (finiteMonoidalDagger symmetricLaws boundaryGeometry).dualIso_eq
    (@HasRightDual.exact _ _ _ _ (RightRigidCategory.rightDual I)) exactPairingUnit
    (@HasLeftDual.exact _ _ _ _ (LeftRigidCategory.leftDual I)) exactPairingUnit
    (finite_ev_adjoint symmetricLaws boundaryGeometry I) (finiteMonoidalDagger symmetricLaws
      boundaryGeometry).unit_adjoint
    (ObjectProperty.hom_ext _ (finite_rightUnitIso_unitary symmetricLaws boundaryGeometry partitionFunction
      traceFolds))

end Wormholes.TracePairingData.CBU
