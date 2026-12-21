module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import TauCeti.CategoryTheory.Monoidal.Rigid.Mate

/-!
# Comparisons of chosen duals

These equations use specific exact pairings. They require no ambient choice of
duals and present the action on the coevaluation and evaluation using tensors with identities.
-/

public section

open CategoryTheory MonoidalCategory

namespace UnitaryDuality

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X Y Z : C}

section Right

variable (p : ExactPairing X Y) (q : ExactPairing X Z)

/-- The canonical comparison carries the first coevaluation to the second. -/
theorem rightDualIso_coev :
    p.coevaluation' ≫ (𝟙 X ⊗ₘ (rightDualIso p q).hom) = q.coevaluation' := by
  rw [id_tensorHom, ExactPairing.rightDualIso_hom]
  have e := ExactPairing.coevaluation_comp_rightMate q p (𝟙 X)
  rw [id_whiskerRight, Category.comp_id] at e
  exact e

/-- The inverse comparison precomposed with the first evaluation gives the second. -/
theorem rightDualIso_ev :
    ((rightDualIso p q).inv ⊗ₘ 𝟙 X) ≫ p.evaluation' = q.evaluation' := by
  rw [tensorHom_id]
  exact ExactPairing.rightDualIso_inv_whiskerRight_evaluation p q

/-- A morphism out of a right dual is determined by its action on the coevaluation. -/
theorem cancel_right_coev (g h : Y ⟶ Z)
    (he : p.coevaluation' ≫ (𝟙 X ⊗ₘ g) = p.coevaluation' ≫ (𝟙 X ⊗ₘ h)) :
    g = h := by
  apply (cancel_epi (ρ_ Y).hom).mp
  let : ExactPairing X Y := p
  change η_ X Y ≫ (𝟙 X ⊗ₘ g) = η_ X Y ≫ (𝟙 X ⊗ₘ h) at he
  simpa only [id_tensorHom, tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft] using
    congrArg (tensorLeftHomEquiv (𝟙_ C) X Y Z).symm he

end Right

section Left

variable (p : ExactPairing Y X) (q : ExactPairing Z X)

/-- The canonical comparison carries the first coevaluation to the second. -/
theorem leftDualIso_coev :
    p.coevaluation' ≫ ((leftDualIso p q).hom ⊗ₘ 𝟙 X) = q.coevaluation' := by
  rw [tensorHom_id, ExactPairing.leftDualIso_hom]
  have e := ExactPairing.coevaluation_comp_leftMate q p (𝟙 X)
  rw [whiskerLeft_id, Category.comp_id] at e
  exact e

/-- Precomposing the first evaluation with the inverse comparison gives the second. -/
theorem leftDualIso_ev :
    (𝟙 X ⊗ₘ (leftDualIso p q).inv) ≫ p.evaluation' = q.evaluation' := by
  rw [id_tensorHom, ExactPairing.leftDualIso_inv]
  have e := ExactPairing.leftMate_comp_evaluation p q (𝟙 X)
  rw [id_whiskerRight, Category.id_comp] at e
  exact e

/-- A morphism out of a left dual is determined by its action on the coevaluation. -/
theorem cancel_left_coev (g h : Y ⟶ Z)
    (he : p.coevaluation' ≫ (g ⊗ₘ 𝟙 X) = p.coevaluation' ≫ (h ⊗ₘ 𝟙 X)) :
    g = h := by
  rw [tensorHom_id, tensorHom_id] at he
  exact @ExactPairing.leftHom_ext C _ _ Y X Z p g h he

end Left

end UnitaryDuality
