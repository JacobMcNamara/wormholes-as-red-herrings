module

public import WStar.Normal
public import Wormholes.OperatorPredual

/-! Compatibility names for `WStar.Normal`. -/

public section

namespace Wormholes.OperatorPredual

export WStar.OperatorPredual (
  transpose transpose_apply weakTranspose weakTranspose_apply transpose_mem preadjoint
  preadjoint_apply preadjoint_norm_le weakMap weakMap_apply weakMap_evaluate
  continuous_evaluate_map)

end Wormholes.OperatorPredual
