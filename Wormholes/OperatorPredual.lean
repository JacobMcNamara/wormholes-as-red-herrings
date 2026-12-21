module

public import WStar.Predual
public import Mathlib

/-! Compatibility names for `WStar.Predual`. -/

public section

namespace Wormholes.OperatorPredual

export WStar.OperatorPredual (
  Family coefficient coefficient_apply coefficient_norm_le space normedSpaceGroup
  normedSpaceComplex dualSpaceGroup matrixCoeff matrixCoeff_apply matrixCoeff_norm_le
  matrixCoeff_add_left matrixCoeff_smul_left matrixCoeff_add_right matrixCoeff_smul_right
  dual_ext rieszFunctional rieszVector rieszVector_inner rieszVector_norm_le operator
  operator_inner operator_norm_le reconstruct reconstruct_inner reconstruct_norm_le
  reconstruct_unique reconstruct_coeff_eq reconstruct_mem_of_coefficients
  reconstruct_intertwines evaluate evaluate_apply reconstruct_evaluate evaluate_norm
  spaceComplete dualEquiv dualEquiv_apply dualEquiv_symm)

end Wormholes.OperatorPredual
