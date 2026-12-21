module

public import Wormholes.BUTensorCornerIso
public import Wormholes.BUTensorCornerUnit

/-!
# Normalization of a product of two coevaluations

Insert the second coevaluation between the legs of the first and associate to
pair the two outer objects with their partners in reverse order. Closing
this coevaluation against its dagger multiplies the two original scalar pairings.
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
  {A B V W : CBU.{w} bordisms partitionFunction traceFolds}

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

/-- Nest the coevaluation with legs V and W inside the coevaluation with legs A and B. -/
def productCoev (c : tensorUnit spatial partitionFunction traceFolds ⟶ A ⊠ B)
    (d : tensorUnit spatial partitionFunction traceFolds ⟶ V ⊠ W) :
    tensorUnit spatial partitionFunction traceFolds ⟶ (A ⊠ V) ⊠ W ⊠ B :=
  c ≫ ((insertR symmetricLaws unitorLaws A).hom ⊠ₘ 𝟙 B) ≫ ((𝟙 A ⊠ₘ d) ⊠ₘ 𝟙 B) ≫
    ((tensorAssoc symmetricLaws A V W).inv ⊠ₘ 𝟙 B) ≫ (tensorAssoc symmetricLaws (A ⊠ V) W B).hom

private theorem normalized_comp {f : A ⟶ B} {g : B ⟶ V} {x y : ℂ}
    (h : f ≫ dagger f = x • 𝟙 A) (k : g ≫ dagger g = y • 𝟙 B) :
    (f ≫ g) ≫ dagger (f ≫ g) = (x * y) • 𝟙 A := by
  rw [dagger_comp, Category.assoc, ← Category.assoc g, k, Linear.smul_comp,
    Category.id_comp, Linear.comp_smul, h, smul_smul, mul_comm]

private theorem normalized_insert {x : ℂ} {f : V ⟶ W}
    (h : f ≫ dagger f = x • 𝟙 V) (A B : CBU.{w} bordisms partitionFunction traceFolds) :
    ((𝟙 A ⊠ₘ f) ⊠ₘ 𝟙 B) ≫ dagger ((𝟙 A ⊠ₘ f) ⊠ₘ 𝟙 B) = x • 𝟙 ((A ⊠ V) ⊠ B) := by
  simp only [← tensorMap_dagger, ← tensorMap_comp, dagger_id, Category.id_comp, h,
    tensorMap_smul_right, tensorMap_smul_left, tensorMap_id]

private theorem normalized_iso (i : A ≅ B) (h : i.inv = dagger i.hom) :
    i.hom ≫ dagger i.hom = (1 : ℂ) • 𝟙 A := by
  rw [← h, Iso.hom_inv_id, one_smul]

private theorem normalized_tensor (i : A ≅ B) (h : i.inv = dagger i.hom)
    (V : CBU.{w} bordisms partitionFunction traceFolds) :
    (i.hom ⊠ₘ 𝟙 V) ≫ dagger (i.hom ⊠ₘ 𝟙 V) = (1 : ℂ) • 𝟙 (A ⊠ V) := by
  rw [← tensorMap_dagger, ← tensorMap_comp, ← h, Iso.hom_inv_id,
    dagger_id, Category.id_comp, tensorMap_id, one_smul]

private theorem normalized_inv_tensor (i : A ≅ B) (h : i.inv = dagger i.hom)
    (V : CBU.{w} bordisms partitionFunction traceFolds) :
    (i.inv ⊠ₘ 𝟙 V) ≫ dagger (i.inv ⊠ₘ 𝟙 V) = (1 : ℂ) • 𝟙 (B ⊠ V) := by
  exact normalized_tensor symmetricLaws i.symm (by rw [Iso.symm_inv, Iso.symm_hom, h, dagger_dagger]) V

/-- The scalar pairing of the product coevaluation is the product of the two pairings. -/
theorem productCoev_normalized (c : tensorUnit spatial partitionFunction traceFolds ⟶ A ⊠ B)
    (d : tensorUnit spatial partitionFunction traceFolds ⟶ V ⊠ W)
    (x y : ℂ) (h : c ≫ dagger c = x • 𝟙 (tensorUnit spatial partitionFunction traceFolds))
    (k : d ≫ dagger d = y • 𝟙 (tensorUnit spatial partitionFunction traceFolds)) :
    productCoev symmetricLaws unitorLaws c d ≫ dagger (productCoev symmetricLaws unitorLaws c d) =
      (x * y) • 𝟙 (tensorUnit spatial partitionFunction traceFolds) := by
  have p := normalized_comp h (normalized_comp
    (normalized_tensor symmetricLaws _ (insertR_unitary symmetricLaws unitorLaws A) B)
    (normalized_comp (normalized_insert symmetricLaws k A B) (normalized_comp
      (normalized_inv_tensor symmetricLaws _ (tensorAssoc_unitary symmetricLaws A V W) B)
      (normalized_iso _ (tensorAssoc_unitary symmetricLaws (A ⊠ V) W B)))))
  rw [mul_one, mul_one, one_mul] at p
  exact p

end Wormholes.TracePairingData.CBU
