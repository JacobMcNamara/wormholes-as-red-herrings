module

public import Wormholes.BUProjectedNest
public import Wormholes.BUKetTensor
public import Wormholes.BUTensorCoevGeometry
public import Wormholes.BUImageBarTensorSquare

/-!
# Transporting a nested preparation to the supported product

The outer comparison acts on both the product and its conjugate.
The inner two comparisons appear in reversed order.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 25000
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
local notation "conjugateMap" => barMap symmetricLaws boundaryGeometry.unitorLaws


private theorem transport_coev (e : Y ≅ W) (i : conjugateObj W ≅ W')
    (j : X ⟶ conjugateObj Y) (d : X ⟶ W') (c : 𝕀 ⟶ Y ⊠ X) (q : 𝕀 ⟶ W ⊠ conjugateObj W)
    (hd : j ≫ conjugateMap e.hom ≫ i.hom = d) :
    c ≫ (𝟙 Y ⊠ₘ j) = q ≫ (e.inv ⊠ₘ conjugateMap e.inv) ↔
      c ≫ (e.hom ⊠ₘ d) = q ≫ (𝟙 W ⊠ₘ i.hom) := by
  constructor
  · intro h
    have k := congrArg (fun f : 𝕀 ⟶ Y ⊠ conjugateObj Y => f ≫ (e.hom ⊠ₘ (conjugateMap e.hom ≫ i.hom))) h
    simpa only [Category.assoc, ← tensorMap_comp, Category.id_comp, hd, Iso.inv_hom_id,
      ← Category.assoc (conjugateMap e.inv), ← barMap_comp, barMap_id] using k
  · intro h
    have k := congrArg (fun f : 𝕀 ⟶ W ⊠ W' => f ≫ (e.inv ⊠ₘ (i.inv ≫ conjugateMap e.inv))) h
    simpa only [← hd, Category.assoc, ← tensorMap_comp, Iso.hom_inv_id, Iso.hom_inv_id_assoc,
      ← barMap_comp, barMap_id, Category.id_comp, Category.comp_id] using k

private def prepare (x : 𝕀 ⟶ X ⊠ W) (y : 𝕀 ⟶ Y ⊠ W') : 𝕀 ⟶ (X ⊠ Y) ⊠ W' ⊠ W :=
  @tensorPreparation _ _ 𝕄 X W Y W' x y

private theorem compare_nest {M N : CBU.{w} bordisms partitionFunction traceFolds}
    (x : 𝕀 ⟶ X ⊠ W) (y : 𝕀 ⟶ Y ⊠ W')
    (p : W = X') (q : W' = Y') (f : X ⊠ Y ⟶ M) (g : Y' ⊠ X' ⟶ N)
    (a : 𝕀 ⟶ X ⊠ X') (b : 𝕀 ⟶ Y ⊠ Y')
    (ha : x ≫ (𝟙 X ⊠ₘ (eqToIso p).hom) = a) (hb : y ≫ (𝟙 Y ⊠ₘ (eqToIso q).hom) = b) :
    prepare symmetricLaws boundaryGeometry x y ≫ (f ⊠ₘ (((eqToIso q).hom ⊠ₘ (eqToIso p).hom) ≫ g)) =
      prepare symmetricLaws boundaryGeometry a b ≫ (f ⊠ₘ g) := by
  subst X' Y'
  simp only [eqToIso_refl, Iso.refl_hom, tensorMap_id, Category.comp_id, Category.id_comp] at ha hb ⊢
  rw [ha, hb]

private theorem tensorCoev_eq (x : 𝕀 ⟶ X ⊠ conjugateObj X) (y : 𝕀 ⟶ Y ⊠ conjugateObj Y) :
    tensorCoev symmetricLaws boundaryGeometry x y = prepare symmetricLaws boundaryGeometry x y := rfl

private theorem transport_bar_legs
    (x : 𝕀 ⟶ X ⊠ conjugateObj X) (y : 𝕀 ⟶ Y ⊠ conjugateObj Y)
    (p : conjugateObj X ≅ X') (q : conjugateObj Y ≅ Y') (f : X ⊠ Y ⟶ W) (g : Y' ⊠ X' ⟶ W')
    (a : 𝕀 ⟶ X ⊠ X') (b : 𝕀 ⟶ Y ⊠ Y')
    (ha : x ≫ (𝟙 X ⊠ₘ p.hom) = a) (hb : y ≫ (𝟙 Y ⊠ₘ q.hom) = b)
    (e : conjugateObj X = X') (i : conjugateObj Y = Y') (hp : p = eqToIso e) (hq : q = eqToIso i) :
    tensorCoev symmetricLaws boundaryGeometry x y ≫ (f ⊠ₘ ((q.hom ⊠ₘ p.hom) ≫ g)) =
      prepare symmetricLaws boundaryGeometry a b ≫ (f ⊠ₘ g) := by
  subst p q
  rw [tensorCoev_eq]
  exact compare_nest symmetricLaws boundaryGeometry x y e i f g a b ha hb

private theorem barCoev_map' (a : A.HSProjector) :
    barCoev.{w} symmetricLaws boundaryGeometry.unitorLaws a ≫
      (𝟙 (ofProjector A) ⊠ₘ (imageBarIso symmetricLaws boundaryGeometry.unitorLaws a).hom) =
        projectedCoev symmetricLaws a :=
  barCoev_map symmetricLaws boundaryGeometry.unitorLaws a

private theorem barIso_eq (a : A.HSProjector) :
    imageBarIso.{w} symmetricLaws boundaryGeometry.unitorLaws a = eqToIso (barObject_ofProjector symmetricLaws
      boundaryGeometry.unitorLaws a) := rfl

variable (ν : ∀ A B, boundaryOps.Iso (disjointUnion.obj (kets.bar B) (kets.bar A))
  (kets.bar (disjointUnion.obj A B)))
  (hν : ∀ {A B C V} (f : bordisms.Hom A B) (g : bordisms.Hom C V),
    boundaryOps.post (ν B V) (boundaryOps.pre (ν A C) (disjointUnion.pair (symmetricLaws.glue.conj g)
      (symmetricLaws.glue.conj f))) =
      symmetricLaws.glue.conj (disjointUnion.pair f g))

private theorem transport_on_images (a : A.HSProjector) (b : B.HSProjector) :
    TensorCoevIdentity.{w} symmetricLaws boundaryGeometry ν hν a b ↔
      prepare symmetricLaws boundaryGeometry (projectedCoev.{w} symmetricLaws a)
        (projectedCoev symmetricLaws b) ≫
        ((imageTensor symmetricLaws A B).hom ⊠ₘ
          ((imageTensor symmetricLaws (symmetricLaws.dualObj b) (symmetricLaws.dualObj a)).hom ≫
            imageMap (symmetricLaws.dualProdIso boundaryGeometry ν hν a b).hom)) =
        projectedCoev symmetricLaws (symmetricLaws.prodHSProjector a b) := by
  have h := transport_coev symmetricLaws boundaryGeometry (imageTensor.{w} symmetricLaws A B)
    (imageBarIso symmetricLaws boundaryGeometry.unitorLaws (symmetricLaws.prodHSProjector a b)) _ _
    (tensorCoev symmetricLaws boundaryGeometry (barCoev symmetricLaws boundaryGeometry.unitorLaws a)
      (barCoev symmetricLaws boundaryGeometry.unitorLaws b))
    (barCoev symmetricLaws boundaryGeometry.unitorLaws (symmetricLaws.prodHSProjector a b))
      (imageBarTensor_square symmetricLaws boundaryGeometry ν hν a b)
  have hk := transport_bar_legs symmetricLaws boundaryGeometry
    (barCoev.{w} symmetricLaws boundaryGeometry.unitorLaws a)
      (barCoev symmetricLaws boundaryGeometry.unitorLaws b)
    (imageBarIso symmetricLaws boundaryGeometry.unitorLaws a)
      (imageBarIso symmetricLaws boundaryGeometry.unitorLaws b)
    (imageTensor symmetricLaws A B).hom
    ((imageTensor symmetricLaws (symmetricLaws.dualObj b) (symmetricLaws.dualObj a)).hom ≫
      imageMap (symmetricLaws.dualProdIso boundaryGeometry ν hν a b).hom)
    (projectedCoev symmetricLaws a) (projectedCoev symmetricLaws b)
    (barCoev_map' symmetricLaws boundaryGeometry a) (barCoev_map' symmetricLaws boundaryGeometry b)
    _ _ (barIso_eq symmetricLaws boundaryGeometry a) (barIso_eq symmetricLaws boundaryGeometry b)
  exact h.trans (iff_of_eq (congrArg₂ Eq hk (barCoev_map' symmetricLaws boundaryGeometry
    (symmetricLaws.prodHSProjector a b))))

private theorem prepare_eq (x : 𝕀 ⟶ X ⊠ W) (y : 𝕀 ⟶ Y ⊠ W') :
    prepare symmetricLaws boundaryGeometry x y = @tensorPreparation _ _ 𝕄 X W Y W' x y := rfl

private theorem projected_coev_nested (a : A.HSProjector) (b : B.HSProjector) :
    prepare symmetricLaws boundaryGeometry (projectedCoev.{w} symmetricLaws a) (projectedCoev symmetricLaws b) ≫
      ((imageTensor symmetricLaws A B).hom ⊠ₘ (imageTensor symmetricLaws (symmetricLaws.dualObj b)
        (symmetricLaws.dualObj a)).hom) =
      projectedState symmetricLaws (symmetricLaws.nestedCoevaluations boundaryGeometry.unitorLaws a b) := by
  rw [projectedCoev, projectedCoev, prepare_eq]
  exact projectedState_nested symmetricLaws boundaryGeometry a (symmetricLaws.dualHSProjector a) b
    (symmetricLaws.dualHSProjector b) (symmetricLaws.coev a) (symmetricLaws.coev b)

private theorem tensor_coev
    (c : 𝕀 ⟶ X ⊠ Y) (a : 𝕀 ⟶ X' ⊠ Y') (f : X ⟶ X') (g : Y ⟶ Y') (d : Y' ⟶ W)
    (ha : c ≫ (f ⊠ₘ g) = a) :
    c ≫ (f ⊠ₘ (g ≫ d)) = a ≫ (𝟙 X' ⊠ₘ d) := by
  rw [← ha, Category.assoc, ← tensorMap_comp, Category.comp_id]

theorem projectedState_injective :
    Function.Injective (projectedState.{w} symmetricLaws (X := A) (Y := B)) := by
  intro f g h
  exact (projectedState_recover.{w} symmetricLaws f).symm.trans <| by
    rw [h, projectedState_recover]

theorem tensorCoevIdentity_iff_nested (a : A.HSProjector) (b : B.HSProjector) :
    TensorCoevIdentity.{w} symmetricLaws boundaryGeometry ν hν a b ↔
      symmetricLaws.nestedCoevaluations boundaryGeometry.unitorLaws a b ≫ symmetricLaws.tensorMap (𝟙
        (symmetricLaws.prod A B)) (symmetricLaws.dualProdIso boundaryGeometry ν hν a b).hom =
        symmetricLaws.coev (symmetricLaws.prodHSProjector a b) := by
  have h := tensor_coev symmetricLaws _ _ _ _ (imageMap (symmetricLaws.dualProdIso boundaryGeometry ν hν a
    b).hom)
    (projected_coev_nested.{w} symmetricLaws boundaryGeometry a b)
  have k := projectedState_tensorMap.{w} symmetricLaws (symmetricLaws.nestedCoevaluations
    boundaryGeometry.unitorLaws a b)
    (𝟙 (symmetricLaws.prod A B)) (symmetricLaws.dualProdIso boundaryGeometry ν hν a b).hom
  rw [imageMap_id] at k
  refine (transport_on_images symmetricLaws boundaryGeometry ν hν a b).trans ?_
  exact (iff_of_eq (congrArg (· = projectedCoev symmetricLaws (symmetricLaws.prodHSProjector a b))
    (h.trans k.symm))).trans
    (projectedState_injective symmetricLaws).eq_iff

theorem tensorCoevIdentity_iff_ketBordism (a : A.HSProjector) (b : B.HSProjector) :
    TensorCoevIdentity.{w} symmetricLaws boundaryGeometry ν hν a b ↔
      symmetricLaws.ketTensor ν partitionFunction traceFolds a.ket b.ket =
        kets.ketHomUnitary partitionFunction _ _ (disjointUnion.tensor partitionFunction _ _ _ _ a.ket b.ket) :=
  (tensorCoevIdentity_iff_nested symmetricLaws boundaryGeometry ν hν a b).trans
    (symmetricLaws.nestedCoevaluations_iff boundaryGeometry.unitorLaws ν a b _
      (symmetricLaws.realizesPost_dualProdIso boundaryGeometry ν hν a b))

end Wormholes.TracePairingData.CBU
