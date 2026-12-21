module

public import Bosonization.TensorPresentation

/-!
# A symmetry from the forward hexagon

For an involutive exchange, the reverse hexagon on X, Y, V is obtained
by inverting the forward hexagon on V, X, Y. This gives a new symmetry
while preserving the specified tensor, associators and unitors.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TensorPresentation

universe v u
variable {K : Type u} [Category.{v} K] (T : TensorPresentation K)

variable (s : ∀ X Y, T.obj X Y ⟶ T.obj Y X)
  (hNat : ∀ {A B X Y : K} (f : A ⟶ X) (g : B ⟶ Y),
    T.map f g ≫ s X Y = s A B ≫ T.map g f)
  (hs : ∀ X Y, s X Y ≫ s Y X = 𝟙 (T.obj X Y))
  (hf : ∀ X Y V, (T.assoc X Y V).hom ≫ s X (T.obj Y V) ≫ (T.assoc Y V X).hom =
    T.map (s X Y) (𝟙 V) ≫ (T.assoc Y X V).hom ≫ T.map (𝟙 Y) (s X V))

include hs hf in
theorem reverse_of_forward (X Y V : K) :
    (T.assoc X Y V).inv ≫ s (T.obj X Y) V ≫ (T.assoc V X Y).inv =
      T.map (𝟙 X) (s Y V) ≫ (T.assoc X V Y).inv ≫ T.map (s X V) (𝟙 Y) := by
  let := T.monoidal
  let e (A B : K) : T.obj A B ≅ T.obj B A := ⟨s A B, s B A, hs A B, hs B A⟩
  have h : T.assoc V X Y ≪≫ e V (T.obj X Y) ≪≫ T.assoc X Y V =
      MonoidalCategory.tensorIso (e V X) (Iso.refl Y) ≪≫ T.assoc X V Y ≪≫
        MonoidalCategory.tensorIso (Iso.refl X) (e V Y) := Iso.ext (hf V X Y)
  have he := congrArg Iso.inv h
  simp only [Iso.trans_inv, Category.assoc, MonoidalCategory.tensorIso_inv, e, Iso.refl_inv] at he
  exact he

/-- Replace the exchange, keeping all the original monoidal data. -/
def withSymmetry : TensorPresentation K :=
  { T with
    swap := fun X Y => ⟨s X Y, s Y X, hs X Y, hs Y X⟩
    swap_nat := hNat
    forward := hf
    reverse := T.reverse_of_forward s hs hf
    symmetry := hs }

/-- The supplied exchange gives a symmetry on the original monoidal category. -/
@[instance_reducible] def symmetricOfForward :
    letI : MonoidalCategory K := T.monoidal
    SymmetricCategory K :=
  (T.withSymmetry s hNat hs hf).symmetric

open MonoidalCategory BraidedCategory in
theorem symmetricOfForward_hom (X Y : K) :
    letI : MonoidalCategory K := T.monoidal
    letI : SymmetricCategory K := T.symmetricOfForward s hNat hs hf
    (β_ X Y).hom = s X Y := rfl

end Wormholes.TensorPresentation

namespace Bosonization.TensorPresentation

export Wormholes.TensorPresentation (reverse_of_forward withSymmetry symmetricOfForward
  symmetricOfForward_hom)

end Bosonization.TensorPresentation
