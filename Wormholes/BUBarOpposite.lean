module

public import Wormholes.TensorPresentation

/-!
# Reversing the order of a monoidal functor

Composition with Mathlib's functor to the monoidal opposite supplies
the reversed monoidal structure. In the original category the comparison
first swaps the two factors and then applies the given tensor comparison.
The unit map is unchanged.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

namespace Wormholes

universe u v

section

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [BraidedCategory K]
  (endofunctor : K ⥤ K) [endofunctor.Monoidal]

theorem comp_mopFunctor_μ (X Y : K) :
    (μ (endofunctor ⋙ mopFunctor K) X Y).unmop =
      (β_ (endofunctor.obj Y) (endofunctor.obj X)).hom ≫ μ endofunctor X Y := rfl

theorem comp_mopFunctor_ε : (ε (endofunctor ⋙ mopFunctor K)).unmop = ε endofunctor :=
  Category.id_comp (ε endofunctor)

end

namespace TensorPresentation

variable {K : Type u} [Category.{v} K] (T : TensorPresentation K) (endofunctor : K ⥤ K)
  (M : @Functor.Monoidal K _ T.monoidal K _ T.monoidal endofunctor)

/-- Identify the reversed comparison from a formula in the original tensor order. -/
theorem comp_mopFunctor_μ_eq (X Y : K)
    {f : T.obj (endofunctor.obj X) (endofunctor.obj Y) ⟶ endofunctor.obj (T.obj X Y)}
    {g : T.obj (endofunctor.obj Y) (endofunctor.obj X) ⟶ endofunctor.obj (T.obj X Y)}
    (hμ : letI : MonoidalCategory K := T.monoidal
          letI : endofunctor.Monoidal := M
          μ endofunctor X Y = f)
    (hrev : (T.swap (endofunctor.obj Y) (endofunctor.obj X)).hom ≫ f = g) :
    letI : MonoidalCategory K := T.monoidal
    letI : SymmetricCategory K := T.symmetric
    letI : endofunctor.Monoidal := M
    (μ (endofunctor ⋙ mopFunctor K) X Y).unmop = g := by
  let : MonoidalCategory K := T.monoidal
  let : SymmetricCategory K := T.symmetric
  let : endofunctor.Monoidal := M
  exact (comp_mopFunctor_μ endofunctor X Y).trans
    ((congrArg (fun t => (T.swap (endofunctor.obj Y) (endofunctor.obj X)).hom ≫ t) hμ).trans hrev)

/-- The same unit arrow serves in both tensor orders. -/
theorem comp_mopFunctor_ε_eq {e : T.one ⟶ endofunctor.obj T.one}
    (hε : letI : MonoidalCategory K := T.monoidal
          letI : endofunctor.Monoidal := M
          ε endofunctor = e) :
    letI : MonoidalCategory K := T.monoidal
    letI : SymmetricCategory K := T.symmetric
    letI : endofunctor.Monoidal := M
    (ε (endofunctor ⋙ mopFunctor K)).unmop = e := by
  let : MonoidalCategory K := T.monoidal
  let : SymmetricCategory K := T.symmetric
  let : endofunctor.Monoidal := M
  exact (comp_mopFunctor_ε endofunctor).trans hε

end TensorPresentation
end Wormholes
