module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Coevaluation identities determine the two adjoint mates

Under the tensor–Hom equivalence a coevaluation identity gives an equality of
morphisms out of the dual of the target, after cancelling a unitor.
Each argument uses only the duals on the indicated side.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

namespace Wormholes

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X Y : C}

/-- Sliding an arrow across the coevaluation for the right dual determines its right mate. -/
theorem rightAdjointMate_of_coev_slide [HasRightDual X] [HasRightDual Y]
    (f : X ⟶ Y) (g : Yᘁ ⟶ Xᘁ)
    (h : η_ X (Xᘁ) ≫ (f ⊗ₘ 𝟙 (Xᘁ)) = η_ Y (Yᘁ) ≫ (𝟙 Y ⊗ₘ g)) :
    rightAdjointMate f = g := by
  apply (cancel_epi (ρ_ (Yᘁ)).hom).mp
  simpa only [tensorHom_id, id_tensorHom,
    tensorLeftHomEquiv_symm_coevaluation_comp_whiskerRight,
    tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft] using
    congrArg (tensorLeftHomEquiv (𝟙_ C) Y (Yᘁ) (Xᘁ)).symm h

/-- Sliding an arrow across the coevaluation for the left dual determines its left mate. -/
theorem leftAdjointMate_of_coev_slide [HasLeftDual X] [HasLeftDual Y]
    (f : X ⟶ Y) (g : (ᘁY : C) ⟶ (ᘁX : C))
    (h : η_ (ᘁX) X ≫ (𝟙 (ᘁX) ⊗ₘ f) = η_ (ᘁY) Y ≫ (g ⊗ₘ 𝟙 Y)) :
    leftAdjointMate f = g := by
  apply (cancel_epi (λ_ (ᘁY)).hom).mp
  simpa only [tensorHom_id, id_tensorHom,
    tensorRightHomEquiv_symm_coevaluation_comp_whiskerLeft,
    tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight] using
    congrArg (tensorRightHomEquiv (𝟙_ C) (ᘁY) Y (ᘁX)).symm h

end Wormholes
