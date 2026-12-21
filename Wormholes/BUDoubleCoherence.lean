module

public import Wormholes.TensorPresentation
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Passing the unit and tensor equations to a monoidal natural transformation

The composite tensor comparison uses the comparison at the conjugates
followed by the image of the original comparison.
-/

@[expose] public section

open CategoryTheory Functor.LaxMonoidal

namespace Wormholes.TensorPresentation

variable {K : Type*} [Category* K] (T : TensorPresentation K) (endofunctor : K ⥤ K)
  (M : @Functor.Monoidal K _ T.monoidal K _ T.monoidal endofunctor)
  (j : 𝟭 K ⟶ endofunctor ⋙ endofunctor)
  (c : ∀ X : K, X ⟶ endofunctor.obj (endofunctor.obj X))
  (u : T.one ⟶ endofunctor.obj T.one)
  (m : ∀ X Y, T.obj (endofunctor.obj X) (endofunctor.obj Y) ⟶ endofunctor.obj (T.obj X Y))

theorem double_isMonoidal
    (hc : ∀ X, j.app X = c X)
    (hu : letI : MonoidalCategory K := T.monoidal
          letI : endofunctor.Monoidal := M
          ε endofunctor = u)
    (hm : ∀ X Y, letI : MonoidalCategory K := T.monoidal
                 letI : endofunctor.Monoidal := M
                 μ endofunctor X Y = m X Y)
    (h₁ : c T.one = u ≫ endofunctor.map u)
    (h₂ : ∀ X Y, T.map (c X) (c Y) ≫ m (endofunctor.obj X) (endofunctor.obj Y) ≫ endofunctor.map (m X Y) =
      c (T.obj X Y)) :
    letI : MonoidalCategory K := T.monoidal
    letI : endofunctor.Monoidal := M
    j.IsMonoidal := by
  let : MonoidalCategory K := T.monoidal
  let : endofunctor.Monoidal := M
  constructor
  · rw [comp_ε, hu, hc]
    exact (Category.id_comp _).trans h₁
  · intro X Y
    rw [comp_μ, hm, hm, hc, hc, hc]
    exact (Category.id_comp _).trans (h₂ X Y).symm

end Wormholes.TensorPresentation
