module

public import WStar.WeakLimit
public import Wormholes.OperatorPredual
public import Wormholes.StrongContinuity

/-! Compatibility names for `WStar.WeakLimit`. -/

public section

namespace Wormholes.OperatorPredual

export WStar.OperatorPredual (
  dense_coefficients tendsto_evaluate_of_coefficients_eventually
  tendsto_evaluate_of_coefficients)

end Wormholes.OperatorPredual
