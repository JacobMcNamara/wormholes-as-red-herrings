module

public import Wormholes.BUFiniteBarTensor
public import Wormholes.BURightMateTensor

/-!
# The order of the four legs of a nested preparation

Moving the second leg of the first preparation across the entire second
preparation puts the legs in the same order as insertion. The insertion
is natural separately in all four legs.
-/

@[expose] public section

open CategoryTheory MonoidalCategory BraidedCategory

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 45000

universe v u

variable {K : Type u} [Category.{v} K] [MonoidalCategory K]

/-- The symmetry moves the second leg across the other preparation as a single block. -/
theorem tensorPreparation_reorder [SymmetricCategory K] {A B C D : K}
    (a : 𝟙_ K ⟶ A ⊗ B) (b : 𝟙_ K ⟶ C ⊗ D) :
    tensorPreparation a b =
      (ρ_ (𝟙_ K)).inv ≫ (a ⊗ₘ b) ≫ (α_ A B (C ⊗ D)).hom ≫
        (𝟙 A ⊗ₘ (β_ B (C ⊗ D)).hom) ≫ (α_ A (C ⊗ D) B).inv ≫
        ((α_ A C D).inv ⊗ₘ 𝟙 B) ≫ (α_ (A ⊗ C) D B).hom := by
  rw [tensorPreparation, tensorHom_def_assoc a b, ← rightUnitor_inv_naturality_assoc,
    id_tensorHom A (β_ B (C ⊗ D)).hom, associator_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, braiding_naturality_right,
    rightUnitor_tensor_inv_assoc, Iso.inv_hom_id_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, rightUnitor_inv_braiding_assoc,
    MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc,
    triangle_assoc_comp_left_inv_assoc]
  simp only [id_tensorHom, tensorHom_id]

private theorem tensorPreparation_insert {A B C D : K}
    (a : 𝟙_ K ⟶ A ⊗ B) (b : 𝟙_ K ⟶ C ⊗ D) :
    tensorPreparation a b = a ≫ insertInnerCoev A B b := by
  simp only [tensorPreparation, insertInnerCoev, comp_whiskerRight, id_tensorHom, tensorHom_id,
    Category.assoc]

/-- Arbitrary maps on the four legs act in the nested order. -/
theorem tensorPreparation_natural {A B C D A' B' C' D' : K}
    (a : 𝟙_ K ⟶ A ⊗ B) (b : 𝟙_ K ⟶ C ⊗ D)
    (p : A ⟶ A') (q : B ⟶ B') (r : C ⟶ C') (s : D ⟶ D') :
    tensorPreparation (a ≫ (p ⊗ₘ q)) (b ≫ (r ⊗ₘ s)) =
      tensorPreparation a b ≫ ((p ⊗ₘ r) ⊗ₘ (s ⊗ₘ q)) := by
  rw [tensorPreparation_insert, tensorPreparation_insert, Category.assoc,
    Category.assoc, insertInnerCoev_naturality]

end Wormholes.TracePairingData.CBU
