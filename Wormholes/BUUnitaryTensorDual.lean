module

public import Wormholes.BUStandardTensor
public import Wormholes.BUFiniteDimensionalNorm

/-!
# Unitarity of the canonical order-reversing tensor comparisons

Apply the comparison theorem to the normalized pairings of the actual
finite full subcategory, including its chosen pairing on the tensor product.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 65000
set_option synthInstance.maxHeartbeats 80000

section

variable {K : Type*} [Category* K] [MonoidalCategory K] {P : ObjectProperty K} [P.IsMonoidal]
  (X Y : P.FullSubcategory) (d : ∀ {A B : K}, (A ⟶ B) → (B ⟶ A))

open MonoidalCategory

private theorem transfer_right_tensor [HasRightDual X] [HasRightDual Y] [HasRightDual (X ⊗ Y)]
    (h : let e := rightDualIso (forgetPair (X := X ⊗ Y) (Y := (X ⊗ Y)ᘁ) HasRightDual.exact)
           (@ExactPairing.tensor K _ _ X.obj Y.obj (Xᘁ).obj (Yᘁ).obj
             (forgetPair (X := X) (Y := Xᘁ) HasRightDual.exact)
             (forgetPair (X := Y) (Y := Yᘁ) HasRightDual.exact))
         e.inv = d e.hom) :
    (rightDualTensorIso X Y).inv.hom = d (rightDualTensorIso X Y).hom.hom := h

private theorem transfer_left_tensor [HasLeftDual X] [HasLeftDual Y] [HasLeftDual (X ⊗ Y)]
    (h : let e := leftDualIso (forgetPair (X := ᘁ(X ⊗ Y)) (Y := X ⊗ Y) HasLeftDual.exact)
           (@ExactPairing.tensor K _ _ (ᘁY).obj (ᘁX).obj Y.obj X.obj
             (forgetPair (X := ᘁY) (Y := Y) HasLeftDual.exact)
             (forgetPair (X := ᘁX) (Y := X) HasLeftDual.exact))
         e.inv = d e.hom) :
    (leftDualTensorIso X Y).inv.hom = d (leftDualTensorIso X Y).hom.hom := h

end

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

local notation "𝕄" => monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws


attribute [local irreducible] SectorResolution.rightPairing SectorResolution.leftPairing

theorem finite_rightDualTensor_unitary (X Y : CBUfd.{w} cylinders partitionFunction traceFolds) :
    letI : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteMonoidal symmetricLaws boundaryGeometry
    letI : RigidCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteRigid symmetricLaws boundaryGeometry
    (rightDualTensorIso X Y).inv.hom = dagger (rightDualTensorIso X Y).hom.hom := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
  let _ := finiteObjects_monoidal.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  let : RigidCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
    finiteRigid symmetricLaws boundaryGeometry
  refine transfer_right_tensor X Y dagger ?_
  exact right_tensor_unitary symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
    (forgetPair (X := X) (Y := Xᘁ) HasRightDual.exact)
    (forgetPair (X := Y) (Y := Yᘁ) HasRightDual.exact)
    (forgetPair (X := X ⊗ Y) (Y := (X ⊗ Y)ᘁ) HasRightDual.exact)
    (finite_right_standard symmetricLaws boundaryGeometry X).1 (finite_right_standard symmetricLaws
      boundaryGeometry Y).1
    (finite_right_standard symmetricLaws boundaryGeometry (X ⊗ Y))

theorem finite_leftDualTensor_unitary (X Y : CBUfd.{w} cylinders partitionFunction traceFolds) :
    letI : MonoidalCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteMonoidal symmetricLaws boundaryGeometry
    letI : RigidCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteRigid symmetricLaws boundaryGeometry
    (leftDualTensorIso X Y).inv.hom = dagger (leftDualTensorIso X Y).hom.hom := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
  let _ := finiteObjects_monoidal.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  let : RigidCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
    finiteRigid symmetricLaws boundaryGeometry
  refine transfer_left_tensor X Y dagger ?_
  exact left_tensor_unitary symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws
    (forgetPair (X := ᘁX) (Y := X) HasLeftDual.exact)
    (forgetPair (X := ᘁY) (Y := Y) HasLeftDual.exact)
    (forgetPair (X := ᘁ(X ⊗ Y)) (Y := X ⊗ Y) HasLeftDual.exact)
    (finite_left_standard symmetricLaws boundaryGeometry X).1 (finite_left_standard symmetricLaws
      boundaryGeometry Y).1
    (finite_left_standard symmetricLaws boundaryGeometry (X ⊗ Y))

end Wormholes.TracePairingData.CBU
