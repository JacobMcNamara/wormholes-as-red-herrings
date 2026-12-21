module

public import Wormholes.BUFiniteReversedBar
public import Wormholes.BUTensorCoevNorm

/-!
# Characterizing the tensor comparison by the preparation of a pair

The dual comparison on a product sends the nested preparation of
the two factors to the preparation of their disjoint union. The
equation detects equality with a given morphism.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 17500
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

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

attribute [local irreducible] CBU.instCategory tensor barObject tensorMap dagger barMap

local notation "𝕀" => tensorUnit spatial partitionFunction traceFolds
local notation "𝕄" => monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws

local notation "conjugateObj" => barObject symmetricLaws boundaryGeometry.unitorLaws

attribute [local irreducible] SectorResolution.rightPairing SectorResolution.leftPairing
  SectorResolution.resolvedCoev SectorResolution.resolvedEvAdjoint

open MonoidalCategory

section

variable {K : Type*} [Category* K] [MonoidalCategory K] {J : ObjectProperty K} [J.IsMonoidal]

private theorem coev_detect {A B D : K} (p : ExactPairing A B) (q : ExactPairing A D)
    (f : D ⟶ B) :
    (rightDualIso p q).inv = f ↔ q.coevaluation' ≫ (𝟙 A ⊗ₘ f) = p.coevaluation' := by
  have h : q.coevaluation' ≫ (𝟙 A ⊗ₘ (rightDualIso p q).inv) = p.coevaluation' := by
    rw [← rightDualIso_coev p q, Category.assoc, tensorHom_comp_tensorHom,
      Iso.hom_inv_id, Category.comp_id, id_tensorHom_id, Category.comp_id]
  exact ⟨fun e => e ▸ h, fun k => cancel_right_coev q _ _ (h.trans k.symm)⟩

def tensorPreparation {A B C D : K} (a : 𝟙_ K ⟶ A ⊗ B) (b : 𝟙_ K ⟶ C ⊗ D) :
    𝟙_ K ⟶ (A ⊗ C) ⊗ (D ⊗ B) :=
  a ≫ ((ρ_ A).inv ⊗ₘ 𝟙 B) ≫ ((𝟙 A ⊗ₘ b) ⊗ₘ 𝟙 B) ≫
    ((α_ A C D).inv ⊗ₘ 𝟙 B) ≫ (α_ (A ⊗ C) D B).hom

def tensorComparison (A D : J.FullSubcategory)
    [HasRightDual A] [HasRightDual D] [HasRightDual (A ⊗ D)] :
    (Dᘁ).obj ⊗ (Aᘁ).obj ≅ ((A ⊗ D)ᘁ).obj :=
  J.ι.mapIso (rightDualTensorIso A D).symm

private def Test {A B D : K} (e : B ≅ D) (f : B ⟶ D)
    (a : 𝟙_ K ⟶ A ⊗ B) (b : 𝟙_ K ⟶ A ⊗ D) : Prop :=
  e.hom = f ↔ a ≫ (𝟙 A ⊗ₘ f) = b

private theorem detect (A D : J.FullSubcategory)
    [HasRightDual A] [HasRightDual D] [HasRightDual (A ⊗ D)]
    (a : 𝟙_ K ⟶ A.obj ⊗ (Aᘁ).obj) (b : 𝟙_ K ⟶ D.obj ⊗ (Dᘁ).obj)
    (c : 𝟙_ K ⟶ (A.obj ⊗ D.obj) ⊗ ((A ⊗ D)ᘁ).obj)
    (ha : (η_ A (Aᘁ)).hom = a) (hb : (η_ D (Dᘁ)).hom = b)
    (hc : (η_ (A ⊗ D) ((A ⊗ D)ᘁ)).hom = c)
    (f : (Dᘁ).obj ⊗ (Aᘁ).obj ⟶ ((A ⊗ D)ᘁ).obj) :
    Test (tensorComparison A D) f (tensorPreparation a b) c := by
  subst a b c
  let p := forgetPair (X := A) (Y := Aᘁ) HasRightDual.exact
  let q := forgetPair (X := D) (Y := Dᘁ) HasRightDual.exact
  let r := forgetPair (X := A ⊗ D) (Y := (A ⊗ D)ᘁ) HasRightDual.exact
  have h := coev_detect r
    (@ExactPairing.tensor K _ _ A.obj D.obj (Aᘁ).obj (Dᘁ).obj p q) f
  rw [tensorPairing_coev p q] at h
  exact h

end

/-- The comparison goes from the tensor product of the conjugates
in reverse order to the conjugate of the tensor product. -/
def finiteBarTensor (hx : IsFiniteDimensional cylinders X) (hy : IsFiniteDimensional cylinders Y) :
    conjugateObj Y ⊠ conjugateObj X ≅ conjugateObj (X ⊠ Y) := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
  let _ := finiteObjects_monoidal.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  let : RigidCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
    finiteRigid symmetricLaws boundaryGeometry
  exact tensorComparison (⟨X, hx⟩ : CBUfd.{w} cylinders partitionFunction traceFolds) (⟨Y, hy⟩ :
    CBUfd.{w} cylinders partitionFunction traceFolds)

private theorem test_iff (e : Y ≅ W) (f : Y ⟶ W) (a : 𝕀 ⟶ X ⊠ Y) (b : 𝕀 ⟶ X ⊠ W) :
    @Test _ _ 𝕄 X Y W e f a b ↔ (e.hom = f ↔ a ≫ (𝟙 X ⊠ₘ f) = b) := Iff.rfl

private theorem testFinite (A D : CBUfd.{w} cylinders partitionFunction traceFolds)
    (f : conjugateObj D.obj ⊠ conjugateObj A.obj ⟶ conjugateObj (A.obj ⊠ D.obj)) :
    letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
    letI := finiteObjects_monoidal.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
      (traceFolds := traceFolds)
    letI : RigidCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
      finiteRigid symmetricLaws boundaryGeometry
    Test (tensorComparison A D) f
      (@tensorPreparation _ _ 𝕄 A.obj (conjugateObj A.obj) D.obj (conjugateObj D.obj)
        (finiteCoev symmetricLaws boundaryGeometry.unitorLaws A.property)
        (finiteCoev symmetricLaws boundaryGeometry.unitorLaws D.property))
          (finiteCoev symmetricLaws boundaryGeometry.unitorLaws (A ⊗ D).property) := by
  let : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) := 𝕄
  let _ := finiteObjects_monoidal.{w} symmetricLaws boundaryGeometry (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)
  let : RigidCategory (CBUfd.{w} cylinders partitionFunction traceFolds) :=
    finiteRigid symmetricLaws boundaryGeometry
  exact detect A D _ _ _ (finite_right_coev symmetricLaws boundaryGeometry A)
    (finite_right_coev symmetricLaws boundaryGeometry D)
    (finite_right_coev symmetricLaws boundaryGeometry (A ⊗ D)) f

def tensorCoev (a : 𝕀 ⟶ X ⊠ conjugateObj X) (b : 𝕀 ⟶ Y ⊠ conjugateObj Y) :
    𝕀 ⟶ (X ⊠ Y) ⊠ conjugateObj Y ⊠ conjugateObj X :=
  @tensorPreparation _ _ 𝕄 X (conjugateObj X) Y (conjugateObj Y) a b

private theorem testRaw (hx : IsFiniteDimensional cylinders X) (hy : IsFiniteDimensional cylinders Y)
    (f : conjugateObj Y ⊠ conjugateObj X ⟶ conjugateObj (X ⊠ Y)) :
    @Test _ _ 𝕄 (X ⊠ Y) (conjugateObj Y ⊠ conjugateObj X) (conjugateObj (X ⊠ Y))
      (finiteBarTensor symmetricLaws boundaryGeometry hx hy) f
      (tensorCoev symmetricLaws boundaryGeometry (finiteCoev symmetricLaws boundaryGeometry.unitorLaws hx)
        (finiteCoev symmetricLaws boundaryGeometry.unitorLaws hy))
      (finiteCoev symmetricLaws boundaryGeometry.unitorLaws (hx.tensor symmetricLaws boundaryGeometry hy)) :=
  testFinite symmetricLaws boundaryGeometry ⟨X, hx⟩ ⟨Y, hy⟩ f

theorem finiteBarTensor_eq_iff (hx : IsFiniteDimensional cylinders X) (hy : IsFiniteDimensional cylinders Y)
    (f : conjugateObj Y ⊠ conjugateObj X ⟶ conjugateObj (X ⊠ Y)) :
    (finiteBarTensor symmetricLaws boundaryGeometry hx hy).hom = f ↔
      tensorCoev symmetricLaws boundaryGeometry (finiteCoev symmetricLaws boundaryGeometry.unitorLaws hx)
        (finiteCoev symmetricLaws boundaryGeometry.unitorLaws hy) ≫
        (𝟙 (X ⊠ Y) ⊠ₘ f) = finiteCoev symmetricLaws boundaryGeometry.unitorLaws (hx.tensor symmetricLaws
          boundaryGeometry hy) :=
  (test_iff symmetricLaws boundaryGeometry (X := X ⊠ Y) (Y := conjugateObj Y ⊠ conjugateObj X)
    (W := conjugateObj (X ⊠ Y))
    (finiteBarTensor symmetricLaws boundaryGeometry hx hy) f
    (tensorCoev symmetricLaws boundaryGeometry (finiteCoev symmetricLaws boundaryGeometry.unitorLaws hx)
      (finiteCoev symmetricLaws boundaryGeometry.unitorLaws hy))
    (finiteCoev symmetricLaws boundaryGeometry.unitorLaws (hx.tensor symmetricLaws boundaryGeometry hy))).mp
      (testRaw symmetricLaws boundaryGeometry hx hy f)

end Wormholes.TracePairingData.CBU
