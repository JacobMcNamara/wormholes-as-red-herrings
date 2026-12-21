module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import Wormholes.BUComparisonEquations

/-!
# The symmetric double dual comparison

For two successive right duals, the symmetry makes the original object
another right dual of the intermediate object. Comparing those right
duals gives the canonical map from the object to its double dual.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

namespace Wormholes

universe v u

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [SymmetricCategory K]
  {X Y Z : K} (p : ExactPairing X Y) (q : ExactPairing Y Z)

/-- Compare the symmetric reversal of the first pairing with the second pairing. -/
def symmetricPivot : X ≅ Z :=
  rightDualIso (@BraidedCategory.exactPairing_swap K _ _ _ X Y p) q

/-- The comparison sends the symmetrically exchanged first coevaluation to the second coevaluation. -/
theorem symmetricPivot_coev :
    p.coevaluation' ≫ (β_ X Y).hom ≫ (𝟙 Y ⊗ₘ (symmetricPivot p q).hom) = q.coevaluation' := by
  rw [SymmetricCategory.braiding_swap_eq_inv_braiding Y X, ← Category.assoc]
  exact rightDualIso_coev (@BraidedCategory.exactPairing_swap K _ _ _ X Y p) q

end Wormholes
