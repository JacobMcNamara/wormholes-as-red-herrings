module

public import Mathlib.CategoryTheory.Monoidal.Linear
public import TauCeti.Analysis.CStarAlgebra.Category.Functor

/-!
# Norms in monoidal C*-categories

Tensoring on either side is contractive by automatic contractivity of
linear dagger functors. No rigidity or faithfulness is required.
-/

public section

open CategoryTheory MonoidalCategory TauCeti

namespace WStar

section
variable {C : Type*} [Category* C] [DaggerCategory C]
variable [MonoidalCategory C]
  (tensor : ∀ {A B D E : C} (f : A ⟶ B) (g : D ⟶ E), dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g)

include tensor

theorem preservesDagger_tensorLeft (X : C) : (tensorLeft X).PreservesDagger where
  map_dagger {Y Z} f := by
    change X ◁ dagger f = dagger (X ◁ f)
    rw [← id_tensorHom, ← id_tensorHom X f, tensor, dagger_id]

theorem preservesDagger_tensorRight (X : C) : (tensorRight X).PreservesDagger where
  map_dagger {Y Z} f := by
    change dagger f ▷ X = dagger (f ▷ X)
    rw [← tensorHom_id, ← tensorHom_id f X, tensor, dagger_id]

end

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C] {W X Y Z : C}

theorem norm_comp_unitary (f : X ⟶ Y) {u : Y ⟶ Z} (hu : IsUnitary u) :
    ‖f ≫ u‖ = ‖f‖ := by
  apply (sq_eq_sq₀ (CStarCategory.norm_nonneg _) (CStarCategory.norm_nonneg _)).mp
  rw [← CStarCategory.norm_self_comp_dagger, dagger_comp, Category.assoc,
    ← Category.assoc u, hu.hom_dagger_id, Category.id_comp, CStarCategory.norm_self_comp_dagger]

theorem norm_unitary_comp {u : X ⟶ Y} (hu : IsUnitary u) (f : Y ⟶ Z) :
    ‖u ≫ f‖ = ‖f‖ := by
  rw [← CStarCategory.norm_dagger, dagger_comp, norm_comp_unitary _ hu.dagger,
    CStarCategory.norm_dagger]

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  (tensor : ∀ {A B D E : C} (f : A ⟶ B) (g : D ⟶ E), dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g)

include tensor

theorem norm_whiskerLeft_le (X : C) (f : Y ⟶ Z) : ‖X ◁ f‖ ≤ ‖f‖ := by
  let := preservesDagger_tensorLeft tensor X
  exact (tensorLeft X).norm_map_le f

theorem norm_whiskerRight_le (f : X ⟶ Y) (Z : C) : ‖f ▷ Z‖ ≤ ‖f‖ := by
  let := preservesDagger_tensorRight tensor Z
  exact (tensorRight Z).norm_map_le f

theorem norm_tensorHom_le (f : W ⟶ X) (g : Y ⟶ Z) : ‖f ⊗ₘ g‖ ≤ ‖f‖ * ‖g‖ := by
  rw [MonoidalCategory.tensorHom_def]
  exact (CStarCategory.norm_comp_le _ _).trans
    (mul_le_mul (norm_whiskerRight_le tensor f _) (norm_whiskerLeft_le tensor _ g)
      (CStarCategory.norm_nonneg _) (CStarCategory.norm_nonneg _))

end WStar
