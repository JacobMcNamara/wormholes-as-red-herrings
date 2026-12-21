module

public import Wormholes.BURightMateTensor
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Right mates of the braiding

The same crossing appears on the dual side after reversing the order
of the dual factors. This uses the two hexagons and naturality of the
braiding, so the argument also applies to a symmetric monoidal category.
-/

@[expose] public section

open CategoryTheory MonoidalCategory BraidedCategory

namespace Wormholes

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- Crossing the two source legs of nested coevaluations is equivalent to crossing
the two dual legs of the coevaluations nested in the other order. -/
theorem insertInnerCoev_braiding {A B D E : C} (p : 𝟙_ C ⟶ A ⊗ B) (q : 𝟙_ C ⟶ D ⊗ E) :
    (p ≫ insertInnerCoev A B q) ≫ (β_ A D).hom ▷ (E ⊗ B) =
      (q ≫ insertInnerCoev D E p) ≫ (D ⊗ A) ◁ (β_ B E).hom := by
  -- Cross the remaining two middle legs to separate the coevaluations on each side.
  apply (cancel_mono ((α_ (D ⊗ A) E B).inv ≫ (α_ D A E).hom ▷ B ≫
    (D ◁ (β_ A E).hom) ▷ B ≫ (α_ D E A).inv ▷ B ≫ (α_ (D ⊗ E) A B).hom)).mp
  calc
    _ = p ≫ ((ρ_ A).inv ≫ A ◁ q ≫ (β_ A (D ⊗ E)).hom) ▷ B ≫
          (α_ (D ⊗ E) A B).hom := by
      rw [braiding_tensor_right_hom, insertInnerCoev]
      monoidal
    _ = (λ_ (𝟙_ C)).inv ≫ (𝟙_ C) ◁ p ≫ q ▷ (A ⊗ B) := by
      rw [braiding_naturality_right, ← Category.assoc (ρ_ A).inv, rightUnitor_inv_braiding]
      monoidal
    _ = (λ_ (𝟙_ C)).inv ≫ q ▷ (𝟙_ C) ≫ (D ⊗ E) ◁ p := by
      rw [whisker_exchange]
    _ = q ≫ D ◁ ((λ_ E).inv ≫ p ▷ E ≫ (β_ (A ⊗ B) E).hom) ≫
          (α_ D E (A ⊗ B)).inv := by
      rw [braiding_naturality_left, ← Category.assoc (λ_ E).inv, leftUnitor_inv_braiding]
      monoidal
    _ = _ := by
      rw [braiding_tensor_left_hom, insertInnerCoev]
      monoidal

/-- After the canonical tensor comparisons the right mate of a braiding
is the braiding of the right duals. -/
theorem rightDualTensorIso_braiding (X Y : C) [HasRightDual X] [HasRightDual Y]
    [HasRightDual (X ⊗ Y)] [HasRightDual (Y ⊗ X)] :
    rightAdjointMate (β_ X Y).hom ≫ (rightDualTensorIso X Y).hom =
      (rightDualTensorIso Y X).hom ≫ (β_ (Xᘁ) (Yᘁ)).hom := by
  apply cancel_right_coev (HasRightDual.exact : ExactPairing (Y ⊗ X) ((Y ⊗ X)ᘁ))
  change η_ (Y ⊗ X) ((Y ⊗ X)ᘁ) ≫ _ = η_ (Y ⊗ X) ((Y ⊗ X)ᘁ) ≫ _
  rw [id_tensorHom, id_tensorHom, whiskerLeft_comp, whiskerLeft_comp,
    ← Category.assoc, coevaluation_comp_rightAdjointMate, Category.assoc,
    ← whisker_exchange, ← Category.assoc, rightDualTensorIso_coev,
    ← Category.assoc (η_ (Y ⊗ X) ((Y ⊗ X)ᘁ)), rightDualTensorIso_coev]
  exact insertInnerCoev_braiding _ _

end Wormholes
