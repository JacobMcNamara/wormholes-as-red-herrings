module

public import Wormholes.FullSubcategoryPairing

/-!
# Dual comparisons under the full monoidal inclusion

The inclusion keeps the underlying coevaluations, evaluations and structural morphisms.
The comparisons with tensor product duals therefore agree definitionally
with the ambient comparisons, even if only the subcategory is rigid.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

namespace Wormholes

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {P : ObjectProperty C} [P.IsMonoidal] {X Y Z X' Y' : P.FullSubcategory}

/-- Regard a pairing in the full subcategory as a pairing in the ambient category. -/
@[instance_reducible] def forgetPair (p : ExactPairing X Y) : ExactPairing X.obj Y.obj where
  coevaluation' := p.coevaluation'.hom
  evaluation' := p.evaluation'.hom
  coevaluation_evaluation' := congrArg P.ι.map p.coevaluation_evaluation'
  evaluation_coevaluation' := congrArg P.ι.map p.evaluation_coevaluation'

theorem forgetPair_fullSubcategoryPairing (p : ExactPairing X.obj Y.obj) :
    forgetPair (fullSubcategoryPairing P (X := X) (Y := Y) p) = p := rfl

theorem forgetPair_tensor (p : ExactPairing X Y) (q : ExactPairing X' Y') :
    forgetPair (@ExactPairing.tensor _ _ _ X X' Y Y' p q) =
      @ExactPairing.tensor C _ _ X.obj X'.obj Y.obj Y'.obj (forgetPair p) (forgetPair q) := rfl

theorem mapIso_rightDualIso (p : ExactPairing X Y) (q : ExactPairing X Z) :
    P.ι.mapIso (rightDualIso p q) = rightDualIso (forgetPair p) (forgetPair q) := rfl

theorem mapIso_leftDualIso (p : ExactPairing X Z) (q : ExactPairing Y Z) :
    P.ι.mapIso (leftDualIso p q) = leftDualIso (forgetPair p) (forgetPair q) := rfl

variable (X Y : P.FullSubcategory)

theorem mapIso_rightDualTensorIso [HasRightDual X] [HasRightDual Y] [HasRightDual (X ⊗ Y)] :
    P.ι.mapIso (rightDualTensorIso X Y) =
      rightDualIso (forgetPair (X := X ⊗ Y) (Y := (X ⊗ Y)ᘁ) HasRightDual.exact)
        (@ExactPairing.tensor C _ _ X.obj Y.obj (Xᘁ).obj (Yᘁ).obj
          (forgetPair (X := X) (Y := Xᘁ) HasRightDual.exact)
          (forgetPair (X := Y) (Y := Yᘁ) HasRightDual.exact)) := rfl

theorem mapIso_leftDualTensorIso [HasLeftDual X] [HasLeftDual Y] [HasLeftDual (X ⊗ Y)] :
    P.ι.mapIso (leftDualTensorIso X Y) =
      leftDualIso (forgetPair (X := ᘁ(X ⊗ Y)) (Y := X ⊗ Y) HasLeftDual.exact)
        (@ExactPairing.tensor C _ _ (ᘁY).obj (ᘁX).obj Y.obj X.obj
          (forgetPair (X := ᘁY) (Y := Y) HasLeftDual.exact)
          (forgetPair (X := ᘁX) (Y := X) HasLeftDual.exact)) := rfl

end Wormholes
