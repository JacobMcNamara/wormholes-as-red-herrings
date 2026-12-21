module

import EuclideanSemigroup.Injectivity
public import Wormholes.EuclideanEvolution

/-!
# Injectivity of the cylinder operators for β > 0

By self-adjointness and the semigroup law (3.22), a vector in the
kernel at β is in the kernel at β/2 and hence at every β/2ⁿ. Strong
convergence to the identity forces the vector to vanish.
-/

@[expose] public section

namespace Wormholes.TracePairingData.EuclideanEvolution

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {partitionFunction : PartitionFunction reflection} {cylinders :
    bordisms.CylinderSemigroup}
  (evolution : EuclideanEvolution spatial partitionFunction cylinders)

theorem cylinder_injective (A : Obj) (t : ℝ) (ht : 0 < t) :
    Function.Injective (evolution.op (cylinders.cyl A t)) := by
  refine EuclideanSemigroup.injective (fun s => evolution.op (cylinders.cyl A s)) ?_ ?_
    (evolution.nondegenerate A) t ht
  · intro s u hs hu
    rw [cylinders.add A s u hs hu, evolution.comp, ContinuousLinearMap.mul_def]
  · intro s hs
    change (evolution.op (cylinders.cyl A s)).adjoint = evolution.op (cylinders.cyl A s)
    rw [← evolution.adjoint, cylinders.self A s hs]

end Wormholes.TracePairingData.EuclideanEvolution
