module

public import Wormholes.BUFiniteReversedBar

/-!
# Passing from reversed to ordinary tensor order

Use the symmetry to pass from the monoidal opposite to the original category. This records exactly
where the exchange enters the comparison in ordinary tensor order.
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


open MonoidalOpposite Functor.LaxMonoidal

section

variable {K : Type*} [Category* K] [MonoidalCategory K] [RightRigidCategory K]
  [SymmetricCategory K] {d : ∀ {A B : K}, (A ⟶ B) → (B ⟶ A)} (L : MonoidalDaggerLaws d)

private theorem orderedTensor (X Y : K) :
    letI := L.reversedMonoidal
    μ (L.reversed ⋙ unmopFunctor K) X Y =
      (β_ (Xᘁ) (Yᘁ)).hom ≫ (rightDualTensorIso X Y).inv := rfl

end

def finiteOrderedBar : CBUfd.{w} cylinders partitionFunction traceFolds ⥤ CBUfd.{w} cylinders partitionFunction
    traceFolds :=
  finiteReversedBar symmetricLaws boundaryGeometry ⋙ unmopFunctor _

theorem finiteOrderedBar_map (f : X ⟶ Y) :
    ((finiteOrderedBar symmetricLaws boundaryGeometry).map f).hom =
      barMap symmetricLaws boundaryGeometry.unitorLaws f.hom :=
  finiteReversedBar_map symmetricLaws boundaryGeometry f

@[instance_reducible] def finiteOrderedBarMonoidal :
    letI : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteMonoidal symmetricLaws boundaryGeometry
    (finiteOrderedBar.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
      (traceFolds := traceFolds)).Monoidal := by
  let : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
    finiteMonoidal symmetricLaws boundaryGeometry
  let _ := finiteSymmetric.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  let _ := finiteReversedBarMonoidal.{w} symmetricLaws boundaryGeometry (partitionFunction :=
    partitionFunction) (traceFolds := traceFolds)
  exact inferInstanceAs ((finiteReversedBar.{w} symmetricLaws boundaryGeometry (partitionFunction :=
    partitionFunction) (traceFolds := traceFolds) ⋙ unmopFunctor _).Monoidal)

theorem finiteOrderedBar_tensor (X Y : CBUfd.{w} cylinders partitionFunction traceFolds) :
    letI : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteMonoidal symmetricLaws boundaryGeometry
    letI : RigidCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteRigid symmetricLaws boundaryGeometry
    letI := finiteSymmetric.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
      (traceFolds := traceFolds)
    letI := finiteOrderedBarMonoidal.{w} symmetricLaws boundaryGeometry (partitionFunction :=
      partitionFunction) (traceFolds := traceFolds)
    μ (finiteOrderedBar symmetricLaws boundaryGeometry) X Y =
      (β_ (finiteBar symmetricLaws boundaryGeometry X) (finiteBar symmetricLaws boundaryGeometry Y)).hom ≫
        (rightDualTensorIso X Y).inv := by
  let : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
    finiteMonoidal symmetricLaws boundaryGeometry
  let : RigidCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
    finiteRigid symmetricLaws boundaryGeometry
  let _ := finiteSymmetric.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  exact orderedTensor (finiteMonoidalDagger symmetricLaws boundaryGeometry) X Y

@[instance_reducible] def finiteOrderedBarBraided :
    letI : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteMonoidal symmetricLaws boundaryGeometry
    letI := finiteSymmetric.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
      (traceFolds := traceFolds)
    (finiteOrderedBar.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
      (traceFolds := traceFolds)).Braided := by
  let : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
    finiteMonoidal symmetricLaws boundaryGeometry
  let _ := finiteSymmetric.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  let _ := finiteReversedBarBraided.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  exact inferInstanceAs ((finiteReversedBar.{w} symmetricLaws boundaryGeometry (partitionFunction :=
    partitionFunction) (traceFolds := traceFolds) ⋙ unmopFunctor _).Braided)

end Wormholes.TracePairingData.CBU
