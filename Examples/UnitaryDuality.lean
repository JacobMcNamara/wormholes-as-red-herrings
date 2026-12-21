module

import UnitaryDuality

/-! # Uniqueness and unitarity of comparisons for explicit pairings -/

open CategoryTheory MonoidalCategory UnitaryDuality

variable {K : Type*} [Category* K] [MonoidalCategory K] {A B D : K}

-- The coevaluation determines the comparison, even without ambient rigidity.
example (p : ExactPairing A B) (q : ExactPairing A D) (f : B ⟶ D)
    (hf : p.coevaluation' ≫ (𝟙 A ⊗ₘ f) = q.coevaluation') :
    f = (rightDualIso p q).hom :=
  cancel_right_coev p f _ (hf.trans (rightDualIso_coev p q).symm)

open TauCeti

-- Unitarity passes to the comparison of the adjoint left pairings.
example [DaggerCategory K]
    (tensor : ∀ {W X Y Z : K} (f : W ⟶ X) (g : Y ⟶ Z), dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g)
    (p : ExactPairing A B) (q : ExactPairing A D)
    (p' : ExactPairing B A) (q' : ExactPairing D A)
    (hp : dagger p.evaluation' = p'.coevaluation') (hq : dagger q.evaluation' = q'.coevaluation')
    (hu : IsUnitary (rightDualIso p q).hom) : IsUnitary (leftDualIso p' q').hom := by
  rw [← dualIso_eq tensor p q p' q' hp hq hu]
  exact hu
