module

import Bosonization

/-!
# The exchange of two odd objects

No decomposition or choice of odd subobject is needed when parity acts by
minus the identity on both objects.
-/

open CategoryTheory Bosonization

variable {K : Type*} [Category* K] [Preadditive K] [Linear ℂ K]
  (T : TensorPresentation K) (v : @MonoidalPreadditive K _ _ T.monoidal)
  (w : @MonoidalLinear ℂ _ K _ _ _ T.monoidal v)
  (t : ∀ X : K, X ⟶ X)
  (hn : ∀ {A B : K} (f : A ⟶ B), f ≫ t B = t A ≫ f)
  (hi : ∀ X, t X ≫ t X = 𝟙 X)
  (hm : ∀ X Y, t (T.obj X Y) = T.map (t X) (t Y))

example (X Y : K) (hx : t X = -𝟙 X) (hy : t Y = -𝟙 Y) :
    ((T.bosonized v w t hn hi hm).swap X Y).hom = -(T.swap X Y).hom := by
  change T.exchangeSign (evenPart t) (oddPart t) t X Y ≫ (T.swap X Y).hom = _
  rw [T.exchangeSign_eq v w, oddPart_of_neg_id t X hx, oddPart_of_neg_id t Y hy,
    T.id, two_smul, sub_add_eq_sub_sub, sub_self, zero_sub, Preadditive.neg_comp, Category.id_comp]

open MonoidalCategory

-- For an existing Mathlib category and trivial parity, the exchange is unchanged.
example [MonoidalCategory K] [SymmetricCategory K] [MonoidalPreadditive K] [MonoidalLinear ℂ K]
    (X Y : K) :
    ((Bosonization.symmetry (fun A : K => 𝟙 A)
      (by intros; rw [Category.comp_id, Category.id_comp])
      (fun A => Category.id_comp _) (fun A B => (id_tensorHom_id A B).symm)).braiding X Y).hom =
      (β_ X Y).hom := by
  rw [symmetry_hom, evenPart_of_id _ X rfl, oddPart_of_id _ X rfl,
    MonoidalPreadditive.zero_tensor, add_zero, id_tensorHom_id, Category.id_comp]
