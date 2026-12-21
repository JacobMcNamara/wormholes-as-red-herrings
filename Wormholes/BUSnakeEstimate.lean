module

public import Wormholes.BUTensorCornerUnit
public import Wormholes.BUTensorCornerIso
public import Wormholes.BUCornerNorm

/-!
# A norm estimate from one conjugate equation

An endomorphism of a dualizable object is recovered by applying it to
the first leg of coevaluation, then contracting with evaluation. The
unitors and associator have norm at most one, so the norm of evaluation
bounds the recovery map, including for the zero object.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 60000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws)
  {X Y : CBU.{w} bordisms partitionFunction traceFolds}

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

private theorem unitary_contracts (a : X ≅ Y) (ha : a.inv = dagger a.hom) :
    ‖a.hom‖ ≤ 1 := by
  have h := cstar_identity a.hom
  rw [← ha, Iso.hom_inv_id] at h
  nlinarith [id_norm_le X]

theorem snake_recover
    (b : tensorUnit spatial partitionFunction traceFolds ⟶ X ⊠ Y) (e : Y ⊠ X ⟶
      tensorUnit spatial partitionFunction traceFolds)
    (hs : (insertL symmetricLaws unitorLaws X).hom ≫ (b ⊠ₘ 𝟙 X) ≫ (tensorAssoc symmetricLaws X Y X).hom ≫
      (𝟙 X ⊠ₘ e) ≫ (insertR symmetricLaws unitorLaws X).inv = 𝟙 X) (p : X ⟶ X) :
    (insertL symmetricLaws unitorLaws X).hom ≫ ((b ≫ (p ⊠ₘ 𝟙 Y)) ⊠ₘ 𝟙 X) ≫
      (tensorAssoc symmetricLaws X Y X).hom ≫
      (𝟙 X ⊠ₘ e) ≫ (insertR symmetricLaws unitorLaws X).inv = p := by
  have hb : ((b ≫ (p ⊠ₘ 𝟙 Y)) ⊠ₘ 𝟙 X) =
      (b ⊠ₘ 𝟙 X) ≫ ((p ⊠ₘ 𝟙 Y) ⊠ₘ 𝟙 X) := by
    rw [← tensorMap_comp, Category.id_comp]
  have he : (p ⊠ₘ 𝟙 (Y ⊠ X)) ≫ (𝟙 X ⊠ₘ e) =
      (𝟙 X ⊠ₘ e) ≫ (p ⊠ₘ 𝟙 (tensorUnit spatial partitionFunction traceFolds)) := by
    rw [← tensorMap_comp, ← tensorMap_comp, Category.id_comp, Category.id_comp,
      Category.comp_id, Category.comp_id]
  have ha := tensorAssoc_natural symmetricLaws p (𝟙 Y) (𝟙 X)
  rw [tensorMap_id] at ha
  rw [hb, Category.assoc, ← Category.assoc ((p ⊠ₘ 𝟙 Y) ⊠ₘ 𝟙 X), ha, Category.assoc,
    ← Category.assoc (p ⊠ₘ 𝟙 (Y ⊠ X)), he, Category.assoc, removeR_natural]
  simpa only [Category.assoc, Category.id_comp] using congrArg (fun f : X ⟶ X => f ≫ p) hs

theorem snake_norm_le
    (b : tensorUnit spatial partitionFunction traceFolds ⟶ X ⊠ Y) (e : Y ⊠ X ⟶
      tensorUnit spatial partitionFunction traceFolds)
    (hs : (insertL symmetricLaws unitorLaws X).hom ≫ (b ⊠ₘ 𝟙 X) ≫ (tensorAssoc symmetricLaws X Y X).hom ≫
      (𝟙 X ⊠ₘ e) ≫ (insertR symmetricLaws unitorLaws X).inv = 𝟙 X) (p : X ⟶ X) :
    ‖p‖ ≤ ‖e‖ * ‖b ≫ (p ⊠ₘ 𝟙 Y)‖ := by
  let z := b ≫ (p ⊠ₘ 𝟙 Y)
  have hl := unitary_contracts _ (insertL_unitary symmetricLaws unitorLaws X)
  have ha := unitary_contracts _ (tensorAssoc_unitary symmetricLaws X Y X)
  have hr : ‖(insertR symmetricLaws unitorLaws X).inv‖ ≤ 1 := by
    rw [insertR_unitary, dagger_norm]
    exact unitary_contracts _ (insertR_unitary symmetricLaws unitorLaws X)
  have hm : ‖(𝟙 X ⊠ₘ e) ≫ (insertR symmetricLaws unitorLaws X).inv‖ ≤ ‖e‖ := by
    refine (comp_norm_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hr).trans ?_)
    exact (tensorMap_norm_le _ _ _ _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (id_norm_le X))
  have ht : ‖(tensorAssoc symmetricLaws X Y X).hom ≫ (𝟙 X ⊠ₘ e) ≫ (insertR symmetricLaws unitorLaws X).inv‖ ≤
    ‖e‖ :=
    (comp_norm_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) ha).trans hm)
  have hz : ‖z ⊠ₘ 𝟙 X‖ ≤ ‖z‖ :=
    (tensorMap_norm_le _ _ _ _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (id_norm_le X))
  refine (congrArg norm (snake_recover symmetricLaws unitorLaws b e hs p)).symm.le.trans ?_
  refine (comp_norm_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hl).trans ?_)
  exact (comp_norm_le _ _).trans (mul_le_mul ht hz (norm_nonneg _) (norm_nonneg _))

theorem snake_estimate
    (b : tensorUnit spatial partitionFunction traceFolds ⟶ X ⊠ Y) (e : Y ⊠ X ⟶
      tensorUnit spatial partitionFunction traceFolds)
    (hs : (insertL symmetricLaws unitorLaws X).hom ≫ (b ⊠ₘ 𝟙 X) ≫ (tensorAssoc symmetricLaws X Y X).hom ≫
      (𝟙 X ⊠ₘ e) ≫ (insertR symmetricLaws unitorLaws X).inv = 𝟙 X) :
    ∃ C : ℝ, ∀ p : X ⟶ X, ‖p‖ ≤ C * ‖b ≫ (p ⊠ₘ 𝟙 Y)‖ :=
  ⟨‖e‖, snake_norm_le symmetricLaws unitorLaws b e hs⟩

end Wormholes.TracePairingData.CBU
