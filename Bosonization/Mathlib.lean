module

public import Bosonization.Symmetry
public import TauCeti.CategoryTheory.Monoidal.Linear

/-!
# Bosonization of an existing Mathlib symmetric monoidal structure

The construction using a simultaneous tensor makes whiskering a tensor with an
identity by definition. Mathlib's whisker identities give the symmetry
corrected by parity on the original monoidal category.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

namespace Bosonization

variable (C : Type*) [Category* C] [MonoidalCategory C] [SymmetricCategory C]

/-- Use an existing symmetric monoidal category as a simultaneous tensor presentation. -/
def ofSymmetric : TensorPresentation C where
  obj X Y := X ⊗ Y
  map f g := f ⊗ₘ g
  one := 𝟙_ C
  assoc := associator
  left X := (λ_ X).symm
  right X := (ρ_ X).symm
  swap := BraidedCategory.braiding
  id := id_tensorHom_id
  comp f g h k := (tensorHom_comp_tensorHom f g h k).symm
  assoc_nat := associator_naturality
  left_nat f := by rw [id_tensorHom]; exact leftUnitor_naturality f
  right_nat f := by rw [tensorHom_id]; exact rightUnitor_naturality f
  swap_nat := BraidedCategory.braiding_naturality
  pentagon W X Y Z := by rw [tensorHom_id, id_tensorHom]; exact pentagon W X Y Z
  triangle X Y := by rw [id_tensorHom, tensorHom_id]; exact triangle X Y
  forward X Y Z := by rw [tensorHom_id, id_tensorHom]; exact BraidedCategory.hexagon_forward X Y Z
  reverse X Y Z := by rw [id_tensorHom, tensorHom_id]; exact BraidedCategory.hexagon_reverse X Y Z
  symmetry := SymmetricCategory.symmetry

variable {C} [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  (t : ∀ X : C, X ⟶ X)
  (hn : ∀ {A B : C} (f : A ⟶ B), f ≫ t B = t A ≫ f)
  (hi : ∀ X, t X ≫ t X = 𝟙 X)
  (hm : ∀ X Y, t (X ⊗ Y) = t X ⊗ₘ t Y)

/-- Correct the braiding by parity, leaving the given monoidal instance in place. -/
@[instance_reducible] def symmetry : SymmetricCategory C :=
  let T := ofSymmetric C
  let v : @MonoidalPreadditive C _ _ T.monoidal :=
    @MonoidalPreadditive.mk C _ _ T.monoidal
      (fun {X _ _} => MonoidalPreadditive.tensor_zero (𝟙 X))
      (fun {X _ _} => MonoidalPreadditive.zero_tensor (𝟙 X))
      (fun {X _ _} f g => MonoidalPreadditive.tensor_add (𝟙 X) f g)
      (fun {X _ _} f g => MonoidalPreadditive.add_tensor f g (𝟙 X))
  let w : @MonoidalLinear ℂ _ C _ _ _ T.monoidal v :=
    @MonoidalLinear.mk ℂ _ C _ _ _ T.monoidal v
      (fun X {_ _} r f => tensorHom_smul r (𝟙 X) f)
      (fun r {_ _} f X => smul_tensorHom r f (𝟙 X))
  let P := T.bosonized v w t hn hi hm
  { braiding := P.swap
    braiding_naturality_right := fun X {_ _} f => by
      rw [← id_tensorHom, ← tensorHom_id]
      exact P.swap_nat (𝟙 X) f
    braiding_naturality_left := fun {_ _} f Y => by
      rw [← id_tensorHom, ← tensorHom_id]
      exact P.swap_nat f (𝟙 Y)
    hexagon_forward := fun X Y Z => by
      rw [← tensorHom_id, ← id_tensorHom]
      exact P.forward X Y Z
    hexagon_reverse := fun X Y Z => by
      rw [← id_tensorHom, ← tensorHom_id]
      exact P.reverse X Y Z
    symmetry := P.symmetry }

/-- The new braiding as a correction followed by the original exchange. -/
theorem symmetry_hom (X Y : C) :
    ((symmetry t hn hi hm).braiding X Y).hom =
      ((evenPart t X ⊗ₘ 𝟙 Y) + (oddPart t X ⊗ₘ t Y)) ≫ (β_ X Y).hom := rfl

end Bosonization
