module

public import Wormholes.TensorPresentation

/-!
# Testing maps on conjugate factors

A test arrow into a conjugated object factors through the double
comparison at its source, followed by the conjugate of a test arrow.
Fullness supplies the latter arrow. Tensor functoriality gives the same
reduction for two and three factors.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TensorPresentation

variable {K : Type*} [Category* K] (T : TensorPresentation K) (J : K → Prop)
  (endofunctor : K ⥤ K) [endofunctor.Full] (e : 𝟭 K ≅ endofunctor ⋙ endofunctor) (hG : ∀ {A}, J A →
    J (endofunctor.obj A))

private theorem bar_factor {A X : K} (a : A ⟶ endofunctor.obj X) :
    ∃ a' : endofunctor.obj A ⟶ X, a = (e.app A).hom ≫ endofunctor.map a' := by
  refine ⟨endofunctor.preimage (X := endofunctor.obj A) (Y := X) ((e.app A).inv ≫ a), ?_⟩
  rw [Functor.map_preimage, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

include e hG

/-- Conjugates of the given test arrows suffice for one conjugated source. -/
theorem bar_ext_one
    (h₁ : ∀ {X W : K} (f g : X ⟶ W),
      (∀ {A}, J A → ∀ a : A ⟶ X, a ≫ f = a ≫ g) → f = g)
    {X W : K} (f g : endofunctor.obj X ⟶ W)
    (h : ∀ {A}, J A → ∀ a : A ⟶ X, endofunctor.map a ≫ f = endofunctor.map a ≫ g) : f = g := by
  apply h₁
  intro A hA a
  obtain ⟨a', rfl⟩ := bar_factor endofunctor e a
  rw [Category.assoc, Category.assoc, h (hG hA) a']

/-- Two conjugate factors may be tested independently. -/
theorem bar_ext_two
    (h₂ : ∀ {X Y W : K} (f g : T.obj X Y ⟶ W),
      (∀ {A B : K}, J A → J B → ∀ (a : A ⟶ X) (b : B ⟶ Y),
        T.map a b ≫ f = T.map a b ≫ g) → f = g)
    {X Y W : K} (f g : T.obj (endofunctor.obj X) (endofunctor.obj Y) ⟶ W)
    (h : ∀ {A B : K}, J A → J B → ∀ (a : A ⟶ X) (b : B ⟶ Y),
      T.map (endofunctor.map a) (endofunctor.map b) ≫ f = T.map (endofunctor.map a) (endofunctor.map b) ≫
        g) : f = g := by
  apply h₂
  intro A B hA hB a b
  obtain ⟨a', rfl⟩ := bar_factor endofunctor e a
  obtain ⟨b', rfl⟩ := bar_factor endofunctor e b
  rw [T.comp, Category.assoc, Category.assoc, h (hG hA) (hG hB) a' b']

/-- The three-factor test keeps the left-associated tensor presentation. -/
theorem bar_ext_three
    (h₃ : ∀ {X Y V W : K} (f g : T.obj (T.obj X Y) V ⟶ W),
      (∀ {A B D : K}, J A → J B → J D → ∀ (a : A ⟶ X) (b : B ⟶ Y) (d : D ⟶ V),
        T.map (T.map a b) d ≫ f = T.map (T.map a b) d ≫ g) → f = g)
    {X Y V W : K} (f g : T.obj (T.obj (endofunctor.obj X) (endofunctor.obj Y)) (endofunctor.obj V) ⟶ W)
    (h : ∀ {A B D : K}, J A → J B → J D → ∀ (a : A ⟶ X) (b : B ⟶ Y) (d : D ⟶ V),
      T.map (T.map (endofunctor.map a) (endofunctor.map b)) (endofunctor.map d) ≫ f =
        T.map (T.map (endofunctor.map a) (endofunctor.map b)) (endofunctor.map d) ≫ g) : f = g := by
  apply h₃
  intro A B D hA hB hD a b d
  obtain ⟨a', rfl⟩ := bar_factor endofunctor e a
  obtain ⟨b', rfl⟩ := bar_factor endofunctor e b
  obtain ⟨d', rfl⟩ := bar_factor endofunctor e d
  rw [T.comp, T.comp, Category.assoc, Category.assoc, h (hG hA) (hG hB) (hG hD) a' b' d']

end Wormholes.TensorPresentation
