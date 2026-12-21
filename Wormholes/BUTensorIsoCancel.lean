module

public import Wormholes.BUTensorCornerUnit

/-!
# Transporting the two coevaluation identities through isomorphisms

The comparison on the conjugate factor intertwines the two versions of
the arrow sliding across the coevaluation. Tensoring its inverse with the identity
then cancels the comparison. The two tensor orders are handled directly.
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
  (symmetricLaws : boundaryOps.SymmetricLaws) {A B X Y X' Y' : CBU.{w} bordisms partitionFunction traceFolds}

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

/-- Transport the coevaluation identity with the conjugate factor on the right. -/
theorem coev_slide_of_comparison (i : X ≅ X') (j : Y ≅ Y')
    (a : tensorUnit spatial partitionFunction traceFolds ⟶ A ⊠ X) (b : tensorUnit spatial partitionFunction
      traceFolds ⟶ B ⊠ Y)
    (a' : tensorUnit spatial partitionFunction traceFolds ⟶ A ⊠ X')
      (b' : tensorUnit spatial partitionFunction traceFolds ⟶ B ⊠ Y')
    (f : A ⟶ B) (g : Y ⟶ X) (g' : Y' ⟶ X')
    (ha : a ≫ (𝟙 A ⊠ₘ i.hom) = a') (hb : b ≫ (𝟙 B ⊠ₘ j.hom) = b')
    (hg : g ≫ i.hom = j.hom ≫ g')
    (h : a' ≫ (f ⊠ₘ 𝟙 X') = b' ≫ (𝟙 B ⊠ₘ g')) :
    a ≫ (f ⊠ₘ 𝟙 X) = b ≫ (𝟙 B ⊠ₘ g) := by
  rw [← ha, ← hb] at h
  simp only [Category.assoc, ← tensorMap_comp, Category.id_comp, Category.comp_id, ← hg] at h
  simpa only [Category.assoc, ← tensorMap_comp, Category.comp_id, Iso.hom_inv_id] using
    congrArg (fun t : tensorUnit spatial partitionFunction traceFolds ⟶ B ⊠ X' => t ≫ (𝟙 B ⊠ₘ i.inv)) h

/-- Transport the coevaluation for the opposite pairing identity with the conjugate factor on the left. -/
theorem evAdjoint_slide_of_comparison (i : X ≅ X') (j : Y ≅ Y')
    (a : tensorUnit spatial partitionFunction traceFolds ⟶ X ⊠ A) (b : tensorUnit spatial partitionFunction
      traceFolds ⟶ Y ⊠ B)
    (a' : tensorUnit spatial partitionFunction traceFolds ⟶ X' ⊠ A)
      (b' : tensorUnit spatial partitionFunction traceFolds ⟶ Y' ⊠ B)
    (f : A ⟶ B) (g : Y ⟶ X) (g' : Y' ⟶ X')
    (ha : a ≫ (i.hom ⊠ₘ 𝟙 A) = a') (hb : b ≫ (j.hom ⊠ₘ 𝟙 B) = b')
    (hg : g ≫ i.hom = j.hom ≫ g')
    (h : a' ≫ (𝟙 X' ⊠ₘ f) = b' ≫ (g' ⊠ₘ 𝟙 B)) :
    a ≫ (𝟙 X ⊠ₘ f) = b ≫ (g ⊠ₘ 𝟙 B) := by
  rw [← ha, ← hb] at h
  simp only [Category.assoc, ← tensorMap_comp, Category.id_comp, Category.comp_id, ← hg] at h
  simpa only [Category.assoc, ← tensorMap_comp, Category.comp_id, Iso.hom_inv_id] using
    congrArg (fun t : tensorUnit spatial partitionFunction traceFolds ⟶ X' ⊠ B => t ≫ (i.inv ⊠ₘ 𝟙 B)) h

end Wormholes.TracePairingData.CBU
