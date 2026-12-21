module

public import WStar.Dagger
public import Wormholes.OperatorNormal

/-! Compatibility names for `WStar.Dagger`. -/

public section

namespace Wormholes.OperatorPredual

export WStar.OperatorPredual (
  conjugateTranspose conjugateTranspose_apply conjugateTranspose_coefficient
  conjugateTranspose_mem preDagger preDagger_apply continuous_evaluate_adjoint
  continuous_evaluate_dagger)

end Wormholes.OperatorPredual
