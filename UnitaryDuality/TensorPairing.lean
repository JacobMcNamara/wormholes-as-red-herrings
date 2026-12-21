module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Tensor products of exact pairings

Expand the coherence maps of Mathlib's tensor pairing into the unitors
and associators. The dual factors occur in reverse order. These formulas
hold in an arbitrary monoidal category.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

namespace UnitaryDuality

universe v u

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] {A B C D : K}
  (p : ExactPairing A B) (q : ExactPairing C D)

theorem tensorPairing_coev :
    (@ExactPairing.tensor K _ _ A C B D p q).coevaluation' =
      p.coevaluation' ≫ ((ρ_ A).inv ⊗ₘ 𝟙 B) ≫
        ((𝟙 A ⊗ₘ q.coevaluation') ⊗ₘ 𝟙 B) ≫
        ((α_ A C D).inv ⊗ₘ 𝟙 B) ≫ (α_ (A ⊗ C) D B).hom := by
  refine (@ExactPairing.tensor_coevaluation K _ _ A C B D p q).trans ?_
  monoidal

theorem tensorPairing_ev :
    (@ExactPairing.tensor K _ _ A C B D p q).evaluation' =
      (α_ D B (A ⊗ C)).hom ≫ (𝟙 D ⊗ₘ (α_ B A C).inv) ≫
        (𝟙 D ⊗ₘ (p.evaluation' ⊗ₘ 𝟙 C)) ≫
        (𝟙 D ⊗ₘ (λ_ C).hom) ≫ q.evaluation' := by
  refine (@ExactPairing.tensor_evaluation K _ _ A C B D p q).trans ?_
  monoidal

end UnitaryDuality
