module

public import Wormholes.PinPlusSupport
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

/-!
# Finite dimension of the positive real Clifford algebra

The vector space equivalence with the exterior algebra transports
the basis indexed by subsets of a finite ordered basis of generators.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus

theorem clifford_finite (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : FiniteDimensional ℝ (CliffordAlgebra (form V)) := by
  let := invertibleOfNonzero (by norm_num : (2 : ℝ) ≠ 0)
  exact Module.Finite.of_basis
    ((Module.finBasis ℝ V).ExteriorAlgebra.map (CliffordAlgebra.equivExterior (form V)).symm)

end Wormholes.PinPlus
