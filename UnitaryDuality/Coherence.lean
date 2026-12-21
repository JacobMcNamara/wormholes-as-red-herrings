module

public import UnitaryDuality.Comparison
public import UnitaryDuality.NestedCups
import TauCeti.CategoryTheory.Monoidal.Rigid.DualFunctor
import TauCeti.CategoryTheory.Monoidal.Rigid.LeftDualFunctor

/-!
# Tensor comparison for chosen duals

Tau Ceti gives the comparison identities for the mates of the forward
associator and unitors. Moving these isomorphisms to the other side gives
the formulas for the inverse structural maps used here. Each occurrence
of a product or unit has its own chosen dual.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

namespace UnitaryDuality

universe v u

section Tensor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

theorem rightDualTensorIso_coev (X Y : C)
    [HasRightDual X] [HasRightDual Y] [HasRightDual (X ⊗ Y)] :
    η_ (X ⊗ Y) ((X ⊗ Y)ᘁ) ≫ (X ⊗ Y) ◁ (rightDualTensorIso X Y).hom =
      η_ X (Xᘁ) ≫ insertInnerCoev X (Xᘁ) (η_ Y (Yᘁ)) :=
  (TauCeti.coevaluation_comp_whiskerLeft_rightDualTensorIso_hom X Y).trans
    (tensorPairing_coev_insert HasRightDual.exact HasRightDual.exact)

section Right

variable {X Y X' Y' : C} [HasRightDual X] [HasRightDual Y]
  [HasRightDual X'] [HasRightDual Y'] [HasRightDual (X ⊗ Y)] [HasRightDual (X' ⊗ Y')]

/-- The canonical comparison intertwines the right mate of a tensor
with the tensor of the right mates in the reverse order. -/
theorem rightDualTensorIso_naturality (f : X ⟶ X') (g : Y ⟶ Y') :
    rightAdjointMate (f ⊗ₘ g) ≫ (rightDualTensorIso X Y).hom =
      (rightDualTensorIso X' Y').hom ≫ (rightAdjointMate g ⊗ₘ rightAdjointMate f) :=
  TauCeti.rightDualTensorIso_hom_naturality f g

end Right

section Left

variable {X Y X' Y' : C} [HasLeftDual X] [HasLeftDual Y]
  [HasLeftDual X'] [HasLeftDual Y'] [HasLeftDual (X ⊗ Y)] [HasLeftDual (X' ⊗ Y')]

/-- The left mate of a tensor product corresponds to the tensor of the
left mates in reverse order, for any choices of the six left duals. -/
theorem leftDualTensorIso_naturality (f : X ⟶ X') (g : Y ⟶ Y') :
    leftAdjointMate (f ⊗ₘ g) ≫ (leftDualTensorIso X Y).hom =
      (leftDualTensorIso X' Y').hom ≫ (leftAdjointMate g ⊗ₘ leftAdjointMate f) :=
  TauCeti.leftDualTensorIso_hom_naturality f g

end Left

variable (X Y Z : C) [HasRightDual X] [HasRightDual Y] [HasRightDual Z]
  [HasRightDual (X ⊗ Y)] [HasRightDual (Y ⊗ Z)]
  [HasRightDual ((X ⊗ Y) ⊗ Z)] [HasRightDual (X ⊗ (Y ⊗ Z))]

/-- Coherence for right duals of three tensor factors with arbitrary
chosen right duals at every parenthesization. -/
theorem rightDualTensorIso_associativity :
    (rightDualTensorIso (X ⊗ Y) Z).hom ≫ Zᘁ ◁ (rightDualTensorIso X Y).hom =
      rightAdjointMate (α_ X Y Z).inv ≫ (rightDualTensorIso X (Y ⊗ Z)).hom ≫
        (rightDualTensorIso Y Z).hom ▷ Xᘁ ≫ (α_ (Zᘁ) (Yᘁ) (Xᘁ)).hom := by
  rw [← Iso.rightAdjointMate_inv, Iso.eq_inv_comp, Iso.rightAdjointMate_hom]
  exact TauCeti.rightDualTensorIso_associativity X Y Z

end Tensor

section Unit

/-- Compare the given right dual of the unit to its canonical self-dual pairing. -/
def rightDualUnitIso (K : Type u) [Category.{v} K] [MonoidalCategory K]
    [D : HasRightDual (𝟙_ K)] : (𝟙_ K)ᘁ ≅ 𝟙_ K :=
  rightDualIso (@HasRightDual.exact K _ _ (𝟙_ K) D) exactPairingUnit

variable {K : Type u} [Category.{v} K] [MonoidalCategory K]

variable (X : K) [HasRightDual X] [D : HasRightDual (𝟙_ K)]

theorem rightDualUnitIso_coev :
    η_ (𝟙_ K) ((𝟙_ K)ᘁ) ≫ (𝟙 (𝟙_ K) ⊗ₘ (rightDualUnitIso K).hom) = (ρ_ (𝟙_ K)).inv :=
  rightDualIso_coev (@HasRightDual.exact K _ _ (𝟙_ K) D) exactPairingUnit

/-- The mate of right unit insertion removes the left unit after comparing duals. -/
theorem rightDualTensorIso_rightUnitor [HasRightDual (X ⊗ 𝟙_ K)] :
    rightAdjointMate (ρ_ X).inv =
      (rightDualTensorIso X (𝟙_ K)).hom ≫ ((rightDualUnitIso K).hom ⊗ₘ 𝟙 (Xᘁ)) ≫
        (λ_ (Xᘁ)).hom := by
  rw [← Category.assoc, ← Iso.comp_inv_eq, tensorHom_id, ← Iso.rightAdjointMate_inv,
    Iso.inv_comp_eq, Iso.rightAdjointMate_hom]
  exact TauCeti.rightDualTensorIso_rightUnitality X

/-- The mate of left unit insertion removes the right unit after comparing duals. -/
theorem rightDualTensorIso_leftUnitor [HasRightDual (𝟙_ K ⊗ X)] :
    rightAdjointMate (λ_ X).inv =
      (rightDualTensorIso (𝟙_ K) X).hom ≫ (𝟙 (Xᘁ) ⊗ₘ (rightDualUnitIso K).hom) ≫
        (ρ_ (Xᘁ)).hom := by
  rw [← Category.assoc, ← Iso.comp_inv_eq, id_tensorHom, ← Iso.rightAdjointMate_inv,
    Iso.inv_comp_eq, Iso.rightAdjointMate_hom]
  exact TauCeti.rightDualTensorIso_leftUnitality X

end Unit

end UnitaryDuality
