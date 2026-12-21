module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Assembling a symmetric monoidal category from a simultaneous tensor

The fields below are the standard Mathlib diagrams with each whisker
written as a tensor with an identity. This lets the diagrams be checked
before any typeclass projections are unfolded.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes

universe t v

structure TensorPresentation (C : Type t) [Category.{v} C] where
  obj : C → C → C
  map : ∀ {X X' Y Y' : C}, (X ⟶ X') → (Y ⟶ Y') → (obj X Y ⟶ obj X' Y')
  one : C
  assoc : ∀ X Y V, obj (obj X Y) V ≅ obj X (obj Y V)
  left : ∀ X, X ≅ obj one X
  right : ∀ X, X ≅ obj X one
  swap : ∀ X Y, obj X Y ≅ obj Y X
  id : ∀ X Y, map (𝟙 X) (𝟙 Y) = 𝟙 (obj X Y)
  comp : ∀ {X Y V A B D} (f : X ⟶ Y) (g : A ⟶ B) (h : Y ⟶ V) (k : B ⟶ D),
    map (f ≫ h) (g ≫ k) = map f g ≫ map h k
  assoc_nat : ∀ {A B D X Y V} (f : A ⟶ X) (g : B ⟶ Y) (h : D ⟶ V),
    map (map f g) h ≫ (assoc X Y V).hom = (assoc A B D).hom ≫ map f (map g h)
  left_nat : ∀ {X Y} (f : X ⟶ Y), map (𝟙 one) f ≫ (left Y).inv = (left X).inv ≫ f
  right_nat : ∀ {X Y} (f : X ⟶ Y), map f (𝟙 one) ≫ (right Y).inv = (right X).inv ≫ f
  swap_nat : ∀ {A B X Y} (f : A ⟶ X) (g : B ⟶ Y),
    map f g ≫ (swap X Y).hom = (swap A B).hom ≫ map g f
  pentagon : ∀ W X Y V, map (assoc W X Y).hom (𝟙 V) ≫ (assoc W (obj X Y) V).hom ≫
    map (𝟙 W) (assoc X Y V).hom = (assoc (obj W X) Y V).hom ≫ (assoc W X (obj Y V)).hom
  triangle : ∀ X Y, (assoc X one Y).hom ≫ map (𝟙 X) (left Y).inv = map (right X).inv (𝟙 Y)
  forward : ∀ X Y V, (assoc X Y V).hom ≫ (swap X (obj Y V)).hom ≫ (assoc Y V X).hom =
    map (swap X Y).hom (𝟙 V) ≫ (assoc Y X V).hom ≫ map (𝟙 Y) (swap X V).hom
  reverse : ∀ X Y V, (assoc X Y V).inv ≫ (swap (obj X Y) V).hom ≫ (assoc V X Y).inv =
    map (𝟙 X) (swap Y V).hom ≫ (assoc X V Y).inv ≫ map (swap X V).hom (𝟙 Y)
  symmetry : ∀ X Y, (swap X Y).hom ≫ (swap Y X).hom = 𝟙 (obj X Y)

namespace TensorPresentation

variable {C : Type t} [Category.{v} C] (p : TensorPresentation C)

@[instance_reducible] def data : MonoidalCategoryStruct C where
  tensorObj := p.obj
  tensorHom := p.map
  whiskerLeft X {_ _} f := p.map (𝟙 X) f
  whiskerRight {_ _} f Y := p.map f (𝟙 Y)
  tensorUnit := p.one
  associator := p.assoc
  leftUnitor X := (p.left X).symm
  rightUnitor X := (p.right X).symm

@[instance_reducible] def monoidal : MonoidalCategory C :=
  letI : MonoidalCategoryStruct C := p.data
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := p.id)
    (id_tensorHom := fun _ {_ _} _ => rfl)
    (tensorHom_id := fun {_ _} _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f g h k => (p.comp f g h k).symm)
    (associator_naturality := fun f g h => p.assoc_nat f g h)
    (leftUnitor_naturality := fun f => p.left_nat f)
    (rightUnitor_naturality := fun f => p.right_nat f)
    (pentagon := p.pentagon)
    (triangle := p.triangle)

@[instance_reducible] def symmetric :
    letI : MonoidalCategory C := p.monoidal
    SymmetricCategory C :=
  letI : MonoidalCategory C := p.monoidal
  { braiding := p.swap
    braiding_naturality_right := fun X {_ _} f => p.swap_nat (𝟙 X) f
    braiding_naturality_left := fun f Y => p.swap_nat f (𝟙 Y)
    hexagon_forward := p.forward
    hexagon_reverse := p.reverse
    symmetry := p.symmetry }

end TensorPresentation
end Wormholes

namespace Bosonization

-- Existing extensions rely on dot notation in the structure's original namespace.
export Wormholes (TensorPresentation)

end Bosonization

namespace Bosonization.TensorPresentation

export Wormholes.TensorPresentation (mk obj map one assoc left right swap id comp assoc_nat
  left_nat right_nat swap_nat pentagon triangle forward reverse symmetry data monoidal symmetric)

end Bosonization.TensorPresentation
