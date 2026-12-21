module

public import Wormholes.BULeftComparisonEquations
public import Wormholes.BURightMateTensor

/-!
# Tensor compatibility of the comparison with the double dual

The left coevaluation of X and the right coevaluation of its left dual
exhibit two right duals of the same object. Comparing their
coevaluations on a tensor product gives the tensor identity.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory HasLeftDual

namespace Wormholes

universe v u

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [RigidCategory K]

-- Use the chosen right dual at a left dual. Mathlib also provides
-- `hasRightDualLeftDual`, which simply reuses the original object.
attribute [local instance high] RightRigidCategory.rightDual

/-- The comparison with the chosen right dual of the left dual. -/
def pivotalOfPairings (X : K) : X ≅ (leftDual X)ᘁ :=
  rightDualIso (HasLeftDual.exact (Y := X)) (HasRightDual.exact (X := leftDual X))

theorem pivotalOfPairings_coev (X : K) :
    η_ (leftDual X) X ≫ leftDual X ◁ (pivotalOfPairings X).hom =
      η_ (leftDual X) ((leftDual X)ᘁ) := by
  rw [← id_tensorHom]
  exact rightDualIso_coev (HasLeftDual.exact (Y := X)) (HasRightDual.exact (X := leftDual X))

private theorem leftTensor_coev (X Y : K) :
    η_ (leftDual (X ⊗ Y)) (X ⊗ Y) ≫ (leftDualTensorIso X Y).hom ▷ (X ⊗ Y) =
      η_ (leftDual Y) Y ≫ insertInnerCoev (leftDual Y) Y (η_ (leftDual X) X) := by
  let p := HasLeftDual.exact (Y := Y)
  let q := HasLeftDual.exact (Y := X)
  let r := HasLeftDual.exact (Y := X ⊗ Y)
  rw [← tensorHom_id]
  exact (leftDualIso_coev r (@ExactPairing.tensor K _ _ (leftDual Y) (leftDual X) Y X p q)).trans
    (tensorPairing_coev_insert p q)

private theorem nestedPivotal_coev (X Y : K) :
    (η_ (leftDual Y) Y ≫ insertInnerCoev (leftDual Y) Y (η_ (leftDual X) X)) ≫
        (leftDual Y ⊗ leftDual X) ◁ ((pivotalOfPairings X).hom ⊗ₘ (pivotalOfPairings Y).hom) =
      η_ (leftDual Y ⊗ leftDual X) ((leftDual Y ⊗ leftDual X)ᘁ) ≫
        (leftDual Y ⊗ leftDual X) ◁ (rightDualTensorIso (leftDual Y) (leftDual X)).hom := by
  rw [rightDualTensorIso_coev, ← id_tensorHom, ← id_tensorHom_id, Category.assoc,
    insertInnerCoev_naturality, ← Category.assoc, id_tensorHom, id_tensorHom,
    pivotalOfPairings_coev, pivotalOfPairings_coev]

/-- The comparison with the left–right double dual respects tensor products. -/
theorem pivotalOfPairings_tensor (X Y : K) :
    (pivotalOfPairings (X ⊗ Y)).hom =
      ((pivotalOfPairings X).hom ⊗ₘ (pivotalOfPairings Y).hom) ≫
        (rightDualTensorIso (leftDual Y) (leftDual X)).inv ≫
          rightAdjointMate (leftDualTensorIso X Y).hom := by
  apply cancel_right_coev (HasLeftDual.exact (Y := X ⊗ Y))
  change η_ (leftDual (X ⊗ Y)) (X ⊗ Y) ≫ _ = η_ (leftDual (X ⊗ Y)) (X ⊗ Y) ≫ _
  rw [id_tensorHom, id_tensorHom, pivotalOfPairings_coev]
  apply (cancel_mono ((leftDualTensorIso X Y).hom ▷ (leftDual (X ⊗ Y))ᘁ)).mp
  rw [← coevaluation_comp_rightAdjointMate, Category.assoc, whisker_exchange, ← Category.assoc,
    leftTensor_coev, whiskerLeft_comp, ← Category.assoc, nestedPivotal_coev, Category.assoc,
    ← whiskerLeft_comp, Iso.hom_inv_id_assoc]

end Wormholes
