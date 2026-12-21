module

public import Bosonization.TensorPresentation
public import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Forward hexagon for the parity-corrected exchange

In the two successive exchanges, slide both actions on the first
factor to the input. The two mixed terms vanish by orthogonality,
and the other two give the correction on the tensor product.
-/

@[expose] public section

open CategoryTheory

namespace Wormholes.TensorPresentation

variable {K : Type*} [Category* K] (T : TensorPresentation K)

private theorem forward_term {X Y V : K} (f f' : X ⟶ X) (g : Y ⟶ Y) (h : V ⟶ V) :
    T.map (T.map f g ≫ (T.swap X Y).hom) (𝟙 V) ≫ (T.assoc Y X V).hom ≫
      T.map (𝟙 Y) (T.map f' h ≫ (T.swap X V).hom) =
    (T.assoc X Y V).hom ≫ T.map (f ≫ f') (T.map g h) ≫
      (T.swap X (T.obj Y V)).hom ≫ (T.assoc Y V X).hom := by
  have h₂ := T.comp (𝟙 Y) (T.map f' h) (𝟙 Y) (T.swap X V).hom
  rw [Category.id_comp] at h₂
  have h₁ := T.comp (T.map (f ≫ f') g) h (T.swap X Y).hom (𝟙 V)
  rw [Category.comp_id] at h₁
  rw [h₂, ← Category.assoc (T.assoc Y X V).hom, ← T.assoc_nat,
    Category.assoc (T.map (T.map (𝟙 Y) f') h), ← Category.assoc, ← T.comp, Category.id_comp,
    Category.assoc (T.map f g),
    ← T.swap_nat, ← Category.assoc (T.map f g), ← T.comp, Category.comp_id,
    h₁, Category.assoc, ← T.forward, ← Category.assoc, T.assoc_nat, Category.assoc]

variable [Preadditive K] (v : @MonoidalPreadditive K _ _ T.monoidal)
  (p n t : ∀ X : K, X ⟶ X) (s : ∀ X Y, T.obj X Y ⟶ T.obj Y X)
  (hs : ∀ X Y, s X Y = (T.map (p X) (𝟙 Y) + T.map (n X) (t Y)) ≫ (T.swap X Y).hom)
  (ht : ∀ X Y, t (T.obj X Y) = T.map (t X) (t Y))
  (hpp : ∀ X, p X ≫ p X = p X) (hnn : ∀ X, n X ≫ n X = n X)
  (hpn : ∀ X, p X ≫ n X = 0) (hnp : ∀ X, n X ≫ p X = 0)

include v hs ht hpp hnn hpn hnp in
/-- The forward hexagon for the parity-corrected exchange. -/
theorem boson_forward (X Y V : K) :
    (T.assoc X Y V).hom ≫ s X (T.obj Y V) ≫ (T.assoc Y V X).hom =
      T.map (s X Y) (𝟙 V) ≫ (T.assoc Y X V).hom ≫ T.map (𝟙 Y) (s X V) := by
  let : MonoidalCategory K := T.monoidal
  let : MonoidalPreadditive K := v
  have addL {A B : K} (f g : A ⟶ B) : T.map (f + g) (𝟙 V) =
      T.map f (𝟙 V) + T.map g (𝟙 V) := v.add_whiskerRight f g
  have addR {A B : K} (f g : A ⟶ B) : T.map (𝟙 Y) (f + g) =
      T.map (𝟙 Y) f + T.map (𝟙 Y) g := v.whiskerLeft_add f g
  have zeroL (f : T.obj Y V ⟶ T.obj Y V) : T.map (0 : X ⟶ X) f = 0 :=
    MonoidalPreadditive.zero_tensor f
  simp only [hs, ht, Preadditive.add_comp, Preadditive.comp_add, addL, addR,
    forward_term, hpp, hnn, hpn, hnp, T.id, zeroL, Limits.zero_comp, Limits.comp_zero,
    add_zero, zero_add, Category.assoc]

end Wormholes.TensorPresentation

namespace Bosonization.TensorPresentation

export Wormholes.TensorPresentation (boson_forward)

end Bosonization.TensorPresentation
