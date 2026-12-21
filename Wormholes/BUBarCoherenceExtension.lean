module

public import Wormholes.TensorPresentation

/-!
# Testing coherence of a tensor comparison on a generating family

For each diagram, precomposition by images of the test maps reduces
both paths to the same diagram at the test objects. The unit comparison
stays fixed. None of the test maps has to be invertible.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TensorPresentation

set_option maxHeartbeats 50000

variable {K : Type*} [Category* K] (T : TensorPresentation K) (J : K → Prop)
  (endofunctor : K ⥤ K) (u : T.one ≅ endofunctor.obj T.one)
  (m : ∀ X Y, T.obj (endofunctor.obj X) (endofunctor.obj Y) ≅ endofunctor.obj (T.obj X Y))
  (hn : ∀ {A B X Y} (a : A ⟶ X) (b : B ⟶ Y),
    T.map (endofunctor.map a) (endofunctor.map b) ≫ (m X Y).hom = (m A B).hom ≫ endofunctor.map (T.map a b))

local infixr:70 " ⊠ " => T.obj
local infixr:70 " ⊠ₘ " => T.map
local notation "Bʳ" => endofunctor.obj
local notation "bʳ" => endofunctor.map


include hn

theorem extend_bar_assoc
    (he : ∀ {X Y V W : K} (f g : (Bʳ X ⊠ Bʳ Y) ⊠ Bʳ V ⟶ W),
      (∀ {A B C}, J A → J B → J C → ∀ (a : A ⟶ X) (b : B ⟶ Y) (c : C ⟶ V),
        ((bʳ a ⊠ₘ bʳ b) ⊠ₘ bʳ c) ≫ f = ((bʳ a ⊠ₘ bʳ b) ⊠ₘ bʳ c) ≫ g) → f = g)
    (hl : ∀ {X Y V}, J X → J Y → J V →
      ((m X Y).hom ⊠ₘ 𝟙 (Bʳ V)) ≫ (m (X ⊠ Y) V).hom ≫ bʳ (T.assoc X Y V).hom =
      (T.assoc (Bʳ X) (Bʳ Y) (Bʳ V)).hom ≫ (𝟙 (Bʳ X) ⊠ₘ (m Y V).hom) ≫ (m X (Y ⊠ V)).hom)
    (X Y V : K) :
    ((m X Y).hom ⊠ₘ 𝟙 (Bʳ V)) ≫ (m (X ⊠ Y) V).hom ≫ bʳ (T.assoc X Y V).hom =
      (T.assoc (Bʳ X) (Bʳ Y) (Bʳ V)).hom ≫ (𝟙 (Bʳ X) ⊠ₘ (m Y V).hom) ≫ (m X (Y ⊠ V)).hom := by
  apply he
  intro A B C ha hb hc a b c
  have hlhs : ((bʳ a ⊠ₘ bʳ b) ⊠ₘ bʳ c) ≫ ((m X Y).hom ⊠ₘ 𝟙 (Bʳ V)) =
      ((m A B).hom ⊠ₘ 𝟙 (Bʳ C)) ≫ (bʳ (a ⊠ₘ b) ⊠ₘ bʳ c) := by
    rw [← T.comp, hn, Category.comp_id, ← T.comp, Category.id_comp]
  have hrhs : (bʳ a ⊠ₘ bʳ b ⊠ₘ bʳ c) ≫ (𝟙 (Bʳ X) ⊠ₘ (m Y V).hom) =
      (𝟙 (Bʳ A) ⊠ₘ (m B C).hom) ≫ (bʳ a ⊠ₘ bʳ (b ⊠ₘ c)) := by
    rw [← T.comp, hn, Category.comp_id, ← T.comp, Category.id_comp]
  rw [← Category.assoc, hlhs, Category.assoc, ← Category.assoc (bʳ (a ⊠ₘ b) ⊠ₘ bʳ c), hn,
    Category.assoc, ← endofunctor.map_comp, T.assoc_nat, endofunctor.map_comp, ← Category.assoc,
    ← Category.assoc, ← Category.assoc, Category.assoc _ _ (bʳ (T.assoc A B C).hom), hl ha hb hc]
  simp only [Category.assoc]
  rw [← Category.assoc _ (T.assoc (Bʳ X) (Bʳ Y) (Bʳ V)).hom, T.assoc_nat,
    Category.assoc, ← Category.assoc (bʳ a ⊠ₘ bʳ b ⊠ₘ bʳ c), hrhs, Category.assoc, hn]

theorem extend_bar_swap
    (he : ∀ {X Y W : K} (f g : Bʳ X ⊠ Bʳ Y ⟶ W),
      (∀ {A B}, J A → J B → ∀ (a : A ⟶ X) (b : B ⟶ Y),
        (bʳ a ⊠ₘ bʳ b) ≫ f = (bʳ a ⊠ₘ bʳ b) ≫ g) → f = g)
    (hl : ∀ {X Y}, J X → J Y → (m X Y).hom ≫ bʳ (T.swap X Y).hom =
      (T.swap (Bʳ X) (Bʳ Y)).hom ≫ (m Y X).hom)
    (X Y : K) :
    (m X Y).hom ≫ bʳ (T.swap X Y).hom =
      (T.swap (Bʳ X) (Bʳ Y)).hom ≫ (m Y X).hom := by
  apply he
  intro A B ha hb a b
  rw [← Category.assoc, hn, Category.assoc, ← endofunctor.map_comp, T.swap_nat, endofunctor.map_comp,
    ← Category.assoc, hl ha hb, Category.assoc, ← hn,
    ← Category.assoc _ (T.swap (Bʳ X) (Bʳ Y)).hom, T.swap_nat, Category.assoc]

theorem extend_bar_left
    (he : ∀ {X W : K} (f g : Bʳ X ⟶ W),
      (∀ {A}, J A → ∀ a : A ⟶ X, bʳ a ≫ f = bʳ a ≫ g) → f = g)
    (hl : ∀ {X}, J X → (T.left (Bʳ X)).inv =
      (u.hom ⊠ₘ 𝟙 (Bʳ X)) ≫ (m T.one X).hom ≫ bʳ (T.left X).inv)
    (X : K) :
    (T.left (Bʳ X)).inv =
      (u.hom ⊠ₘ 𝟙 (Bʳ X)) ≫ (m T.one X).hom ≫ bʳ (T.left X).inv := by
  apply (cancel_epi (T.left (Bʳ X)).hom).mp
  apply he
  intro A ha a
  have hu : bʳ a ≫ (T.left (Bʳ X)).hom =
      (T.left (Bʳ A)).hom ≫ (𝟙 T.one ⊠ₘ bʳ a) := by
    apply (cancel_mono (T.left (Bʳ X)).inv).mp
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.assoc, T.left_nat,
      Iso.hom_inv_id_assoc]
  have hm : (𝟙 T.one ⊠ₘ bʳ a) ≫ (u.hom ⊠ₘ 𝟙 (Bʳ X)) =
      (u.hom ⊠ₘ 𝟙 (Bʳ A)) ≫ (bʳ (𝟙 T.one) ⊠ₘ bʳ a) := by
    rw [endofunctor.map_id, ← T.comp, ← T.comp, Category.id_comp, Category.comp_id,
      Category.id_comp, Category.comp_id]
  simp only [Iso.hom_inv_id, Category.comp_id]
  rw [← Category.assoc, hu, Category.assoc, ← Category.assoc (𝟙 T.one ⊠ₘ bʳ a), hm,
    Category.assoc, ← Category.assoc _ (m T.one X).hom, hn, Category.assoc, ← endofunctor.map_comp,
    T.left_nat, endofunctor.map_comp]
  simp only [← Category.assoc]
  have hk := congrArg (fun f => (T.left (Bʳ A)).hom ≫ f ≫ bʳ a) (hl ha)
  simpa only [Iso.hom_inv_id_assoc, ← Category.assoc, Iso.hom_inv_id, Category.id_comp] using hk

theorem extend_bar_right
    (he : ∀ {X W : K} (f g : Bʳ X ⟶ W),
      (∀ {A}, J A → ∀ a : A ⟶ X, bʳ a ≫ f = bʳ a ≫ g) → f = g)
    (hl : ∀ {X}, J X → (T.right (Bʳ X)).inv =
      (𝟙 (Bʳ X) ⊠ₘ u.hom) ≫ (m X T.one).hom ≫ bʳ (T.right X).inv)
    (X : K) :
    (T.right (Bʳ X)).inv =
      (𝟙 (Bʳ X) ⊠ₘ u.hom) ≫ (m X T.one).hom ≫ bʳ (T.right X).inv := by
  apply (cancel_epi (T.right (Bʳ X)).hom).mp
  apply he
  intro A ha a
  have hu : bʳ a ≫ (T.right (Bʳ X)).hom =
      (T.right (Bʳ A)).hom ≫ (bʳ a ⊠ₘ 𝟙 T.one) := by
    apply (cancel_mono (T.right (Bʳ X)).inv).mp
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.assoc, T.right_nat,
      Iso.hom_inv_id_assoc]
  have hm : (bʳ a ⊠ₘ 𝟙 T.one) ≫ (𝟙 (Bʳ X) ⊠ₘ u.hom) =
      (𝟙 (Bʳ A) ⊠ₘ u.hom) ≫ (bʳ a ⊠ₘ bʳ (𝟙 T.one)) := by
    rw [endofunctor.map_id, ← T.comp, ← T.comp, Category.id_comp, Category.comp_id,
      Category.id_comp, Category.comp_id]
  simp only [Iso.hom_inv_id, Category.comp_id]
  rw [← Category.assoc, hu, Category.assoc, ← Category.assoc (bʳ a ⊠ₘ 𝟙 T.one), hm,
    Category.assoc, ← Category.assoc _ (m X T.one).hom, hn, Category.assoc, ← endofunctor.map_comp,
    T.right_nat, endofunctor.map_comp]
  simp only [← Category.assoc]
  have hk := congrArg (fun f => (T.right (Bʳ A)).hom ≫ f ≫ bʳ a) (hl ha)
  simpa only [Iso.hom_inv_id_assoc, ← Category.assoc, Iso.hom_inv_id, Category.id_comp] using hk

end Wormholes.TensorPresentation
