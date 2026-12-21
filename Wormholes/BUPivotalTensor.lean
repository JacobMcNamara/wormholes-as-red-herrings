module

public import Wormholes.BUDoubleMate
public import Wormholes.BULeftRightTensor
public import Wormholes.BULeftRightUnit
public import Wormholes.BUFiniteTwistIso
public import Wormholes.BUFiniteOrderedBar
public import Wormholes.BUFiniteDualAgreement

/-!
# The dagger comparison is compatible with the tensor product and unit

The left and right tensor comparisons agree on finite objects. Their
common value is unitary. These two facts identify the structure maps of
the double conjugation with those used by the left–right dual equation.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 23000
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
  SectorResolution.resolvedCoev SectorResolution.resolvedEvAdjoint barMap

open Functor.LaxMonoidal

attribute [local instance high] RightRigidCategory.rightDual LeftRigidCategory.leftDual

theorem daggerPivotal_tensor (X Y : CBUfd.{w} cylinders partitionFunction traceFolds) :
    letI : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteMonoidal symmetricLaws boundaryGeometry
    letI := finiteOrderedBarMonoidal.{w} symmetricLaws boundaryGeometry (partitionFunction :=
      partitionFunction) (traceFolds := traceFolds)
    (daggerPivotal symmetricLaws boundaryGeometry (X ⊗ Y)).hom =
      ((daggerPivotal symmetricLaws boundaryGeometry X).hom ⊗ₘ (daggerPivotal symmetricLaws boundaryGeometry
        Y).hom) ≫
        μ (finiteOrderedBar symmetricLaws boundaryGeometry ⋙ finiteOrderedBar symmetricLaws boundaryGeometry)
          X Y := by
  let : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
    finiteMonoidal symmetricLaws boundaryGeometry
  let : RigidCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
    finiteRigid symmetricLaws boundaryGeometry
  let _ := finiteSymmetric.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  let _ := finiteOrderedBarMonoidal.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  have ht := (finiteMonoidalDagger symmetricLaws boundaryGeometry).orderedSquare_tensor X Y
    (finiteDagger_swap symmetricLaws boundaryGeometry)
    (ObjectProperty.hom_ext _ (finite_rightDualTensor_unitary symmetricLaws boundaryGeometry X Y))
  have hc : (rightDualTensorIso X Y).hom = (leftDualTensorIso X Y).hom :=
    congrArg Iso.hom (finite_dualTensorIso_eq symmetricLaws boundaryGeometry X Y)
  rw [hc] at ht
  exact (pivotalOfPairings_tensor X Y).trans
    (congrArg (fun f => ((pivotalOfPairings X).hom ⊗ₘ (pivotalOfPairings Y).hom) ≫ f) ht.symm)

theorem daggerPivotal_unit (partitionFunction : PartitionFunction reflection) (traceFolds :
    bordisms.TraceFolds) :
    letI : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteMonoidal symmetricLaws boundaryGeometry
    letI := finiteOrderedBarMonoidal.{w} symmetricLaws boundaryGeometry (partitionFunction :=
      partitionFunction) (traceFolds := traceFolds)
    (daggerPivotal symmetricLaws boundaryGeometry (𝟙_ (CBUfd.{w} cylinders partitionFunction traceFolds))).hom =
      ε (finiteOrderedBar symmetricLaws boundaryGeometry ⋙ finiteOrderedBar symmetricLaws boundaryGeometry) := by
  let : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
    finiteMonoidal symmetricLaws boundaryGeometry
  let : RigidCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
    finiteRigid symmetricLaws boundaryGeometry
  let _ := finiteSymmetric.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  let _ := finiteOrderedBarMonoidal.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  have hu := (finiteMonoidalDagger.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)).orderedSquare_unit
    (ObjectProperty.hom_ext _ (finite_rightUnitIso_unitary symmetricLaws boundaryGeometry partitionFunction
      traceFolds))
  have hc : (MonoidalDaggerLaws.chosenUnit (CBUfd.{w} cylinders partitionFunction traceFolds)).hom =
      (leftDualUnitIso (CBUfd.{w} cylinders partitionFunction traceFolds)).hom :=
    congrArg Iso.hom (finite_dualUnitIso_eq symmetricLaws boundaryGeometry partitionFunction traceFolds)
  rw [hc] at hu
  exact (pivotalOfPairings_unit (CBUfd.{w} cylinders partitionFunction traceFolds)).trans hu.symm

end Wormholes.TracePairingData.CBU
