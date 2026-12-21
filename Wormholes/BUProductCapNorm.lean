module

public import Wormholes.BUMonoidalLinear

/-!
# Normalization of the product evaluation

The product evaluation first contracts the inner pair and then the
outer pair. In the contraction with its adjoint the unitary structural
maps cancel. The two scalar factors therefore multiply.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws)
  {A B V W : CBU.{w} bordisms partitionFunction traceFolds}

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

/-- Evaluate the middle pair, remove the unit, then evaluate the two outer factors. -/
def productEv (c : B ⊠ A ⟶ tensorUnit spatial partitionFunction traceFolds) (d : W ⊠ V ⟶
    tensorUnit spatial partitionFunction traceFolds) :
    (W ⊠ B) ⊠ (A ⊠ V) ⟶ tensorUnit spatial partitionFunction traceFolds :=
  (tensorAssoc symmetricLaws W B (A ⊠ V)).hom ≫ (𝟙 W ⊠ₘ (tensorAssoc symmetricLaws B A V).inv) ≫
    (𝟙 W ⊠ₘ (c ⊠ₘ 𝟙 V)) ≫ (𝟙 W ⊠ₘ (insertL symmetricLaws unitorLaws V).inv) ≫ d

private def ScaledCoisometry (f : A ⟶ B) (x : ℂ) : Prop := dagger f ≫ f = x • 𝟙 B

private theorem scaledCoisometry_comp {f : A ⟶ B} {g : B ⟶ V} {x y : ℂ}
    (hf : ScaledCoisometry f x) (hg : ScaledCoisometry g y) : ScaledCoisometry (f ≫ g) (x * y) := by
  unfold ScaledCoisometry at *
  rw [dagger_comp, Category.assoc, ← Category.assoc (dagger f) f g, hf,
    Linear.smul_comp, Category.id_comp, Linear.comp_smul, hg, mul_smul]

private theorem scaledCoisometry_pre {f : A ⟶ B} {g : B ⟶ V} {y : ℂ}
    (hf : ScaledCoisometry f 1) (hg : ScaledCoisometry g y) : ScaledCoisometry (f ≫ g) y := by
  simpa only [one_mul] using scaledCoisometry_comp hf hg

private theorem scaledCoisometry_hom {e : A ≅ B} (h : e.inv = dagger e.hom) :
    ScaledCoisometry e.hom 1 := by
  unfold ScaledCoisometry
  rw [← h, Iso.inv_hom_id, one_smul]

private theorem scaledCoisometry_inv {e : A ≅ B} (h : e.inv = dagger e.hom) :
    ScaledCoisometry e.inv 1 := by
  unfold ScaledCoisometry
  rw [h, dagger_dagger, ← h, Iso.hom_inv_id, one_smul]

private theorem scaledCoisometry_tensor_left (V : CBU.{w} bordisms partitionFunction traceFolds) {f : A ⟶ B}
    {x : ℂ}
    (h : ScaledCoisometry f x) : ScaledCoisometry (f ⊠ₘ 𝟙 V) x := by
  unfold ScaledCoisometry at *
  rw [← tensorMap_dagger, dagger_id, ← tensorMap_comp, h, Category.id_comp,
    tensorMap_smul_left, tensorMap_id]

private theorem scaledCoisometry_tensor_right (V : CBU.{w} bordisms partitionFunction traceFolds) {f : A ⟶ B}
    {x : ℂ}
    (h : ScaledCoisometry f x) : ScaledCoisometry (𝟙 V ⊠ₘ f) x := by
  unfold ScaledCoisometry at *
  rw [← tensorMap_dagger, dagger_id, ← tensorMap_comp, h, Category.id_comp,
    tensorMap_smul_right, tensorMap_id]

private theorem productEv_norm
    (c : B ⊠ A ⟶ tensorUnit spatial partitionFunction traceFolds) (d : W ⊠ V ⟶
      tensorUnit spatial partitionFunction traceFolds) (x y : ℂ)
    (hc : ScaledCoisometry c x) (hd : ScaledCoisometry d y) : ScaledCoisometry (productEv symmetricLaws
      unitorLaws c d) (x * y) := by
  have h₁ := scaledCoisometry_hom (tensorAssoc_unitary symmetricLaws W B (A ⊠ V))
  have h₂ := scaledCoisometry_tensor_right symmetricLaws W (scaledCoisometry_inv (tensorAssoc_unitary
    symmetricLaws B A V))
  have h₃ := scaledCoisometry_tensor_right symmetricLaws W (scaledCoisometry_tensor_left symmetricLaws V hc)
  have h₄ := scaledCoisometry_tensor_right symmetricLaws W (scaledCoisometry_inv (insertL_unitary symmetricLaws
    unitorLaws V))
  exact scaledCoisometry_pre h₁ (scaledCoisometry_pre h₂ (scaledCoisometry_comp h₃ (scaledCoisometry_pre h₄ hd)))

theorem productEv_normalized
    (c : B ⊠ A ⟶ tensorUnit spatial partitionFunction traceFolds) (d : W ⊠ V ⟶
      tensorUnit spatial partitionFunction traceFolds)
    (x y : ℂ) (h : dagger c ≫ c = x • 𝟙 (tensorUnit spatial partitionFunction traceFolds))
    (k : dagger d ≫ d = y • 𝟙 (tensorUnit spatial partitionFunction traceFolds)) :
    dagger (productEv symmetricLaws unitorLaws c d) ≫ productEv symmetricLaws unitorLaws c d =
      (x * y) • 𝟙 (tensorUnit spatial partitionFunction traceFolds) := by
  exact productEv_norm symmetricLaws unitorLaws c d x y h k

end Wormholes.TracePairingData.CBU
