module

public import Wormholes.BURightDualUnit
public import Wormholes.BULeftComparisonEquations

/-!
# The unit equation for the comparison with the right dual of the left dual

The comparison is determined by its action on the unit coevaluation. Transporting
the left leg to the unit reduces that action to the mate identity for
the left unit comparison.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

namespace Wormholes

universe v u

/-- Compare the chosen left dual of the unit to its canonical self-dual pairing. -/
def leftDualUnitIso (K : Type u) [Category.{v} K] [MonoidalCategory K]
    [D : HasLeftDual (𝟙_ K)] : (ᘁ(𝟙_ K)) ≅ 𝟙_ K :=
  leftDualIso (@HasLeftDual.exact K _ _ (𝟙_ K) D) exactPairingUnit

private theorem unit_comparison {K : Type u} [Category.{v} K] [MonoidalCategory K]
    {L : K} [HasRightDual L] [D : HasRightDual (𝟙_ K)] (p : ExactPairing L (𝟙_ K)) :
    (rightDualIso p (HasRightDual.exact (X := L))).hom =
      (rightDualUnitIso K).inv ≫ rightAdjointMate (leftDualIso p exactPairingUnit).hom := by
  let j := leftDualIso p exactPairingUnit
  have hj : p.coevaluation' ≫ j.hom ▷ (𝟙_ K) = (ρ_ (𝟙_ K)).inv := by
    rw [← tensorHom_id]
    exact leftDualIso_coev p exactPairingUnit
  have hk : (ρ_ (𝟙_ K)).inv ≫ (𝟙_ K) ◁ (rightDualUnitIso K).inv = η_ (𝟙_ K) ((𝟙_ K)ᘁ) := by
    rw [← id_tensorHom]
    exact rightDualIso_coev exactPairingUnit (@HasRightDual.exact K _ _ (𝟙_ K) D)
  apply cancel_right_coev p
  rw [rightDualIso_coev, id_tensorHom]
  change η_ L (Lᘁ) = p.coevaluation' ≫ L ◁ ((rightDualUnitIso K).inv ≫ rightAdjointMate j.hom)
  apply (cancel_mono (j.hom ▷ Lᘁ)).mp
  rw [Category.assoc, whisker_exchange, ← Category.assoc, hj, whiskerLeft_comp,
    ← Category.assoc, hk, coevaluation_comp_rightAdjointMate]

/-- The unit equation uses the duals selected by the rigid structure at
the unit and at its left dual. -/
theorem pivotalOfPairings_unit (K : Type u) [Category.{v} K] [MonoidalCategory K] [RigidCategory K] :
    letI : HasLeftDual (𝟙_ K) := LeftRigidCategory.leftDual (𝟙_ K)
    letI : HasRightDual (𝟙_ K) := RightRigidCategory.rightDual (𝟙_ K)
    letI : HasRightDual (ᘁ(𝟙_ K)) := RightRigidCategory.rightDual (ᘁ(𝟙_ K))
    (rightDualIso (HasLeftDual.exact (Y := 𝟙_ K)) (HasRightDual.exact (X := ᘁ(𝟙_ K)))).hom =
      (rightDualUnitIso K).inv ≫ rightAdjointMate (leftDualUnitIso K).hom := by
  let : HasLeftDual (𝟙_ K) := LeftRigidCategory.leftDual (𝟙_ K)
  let : HasRightDual (𝟙_ K) := RightRigidCategory.rightDual (𝟙_ K)
  let : HasRightDual (ᘁ(𝟙_ K)) := RightRigidCategory.rightDual (ᘁ(𝟙_ K))
  exact unit_comparison (HasLeftDual.exact (Y := 𝟙_ K))

end Wormholes
