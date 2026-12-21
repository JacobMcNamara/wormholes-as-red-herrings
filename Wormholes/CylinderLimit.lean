module

public import Wormholes.CylinderBound
public import EuclideanSemigroup.Continuity

/-! Compatibility for strong convergence of positive cylinder operators. -/

public section

namespace Wormholes

export EuclideanSemigroup (cylinderJointRange cylinder_tendsto_on_range
  cylinder_strong_tendsto_of_collars dense_cylinderJointRange_of_strong_tendsto
  cylinder_strong_tendsto_iff_dense_jointRange)

end Wormholes
