module

public import Wormholes.IntervalNormalReconstruction

/-! # Identical evolution data with the two source parameters -/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalModel.NormalConjugation

open TracePairingData

universe h

variable {partitionFunction : PartitionFunction sys.reflection}

/-- Repackage the same evolution against the normal source parameters. -/
def toNormalEvolution (evolution : EuclideanEvolution.{h} sys.spatial partitionFunction (cylinders.collars
    thermal)) :
    EuclideanEvolution.{h} source.spatial partitionFunction (collars.collars normalThermal) where
  stateSpace := evolution.stateSpace
  normed := evolution.normed
  innerSpace := evolution.innerSpace
  complete := evolution.complete
  emptyUnitary := evolution.emptyUnitary
  op := evolution.op
  comp := evolution.comp
  adjoint := evolution.adjoint
  scalar := evolution.scalar
  nondegenerate A x := by
    simpa only [normalAtCylinder, at_cylinder] using evolution.nondegenerate A x

/-- Repackage the same evolution against the appendix source parameters. -/
def toAppendixEvolution (evolution : EuclideanEvolution.{h} source.spatial partitionFunction
    (collars.collars normalThermal)) :
    EuclideanEvolution.{h} sys.spatial partitionFunction (cylinders.collars thermal) where
  stateSpace := evolution.stateSpace
  normed := evolution.normed
  innerSpace := evolution.innerSpace
  complete := evolution.complete
  emptyUnitary := evolution.emptyUnitary
  op := evolution.op
  comp := evolution.comp
  adjoint := evolution.adjoint
  scalar := evolution.scalar
  nondegenerate A x := by
    simpa only [normalAtCylinder, at_cylinder] using evolution.nondegenerate A x

@[simp] theorem toAppendixEvolution_toNormalEvolution
    (evolution : EuclideanEvolution.{h} sys.spatial partitionFunction (cylinders.collars thermal)) :
    toAppendixEvolution (toNormalEvolution evolution) = evolution := rfl

@[simp] theorem toNormalEvolution_toAppendixEvolution
    (evolution : EuclideanEvolution.{h} source.spatial partitionFunction (collars.collars normalThermal)) :
    toNormalEvolution (toAppendixEvolution evolution) = evolution := rfl

end Wormholes.PinPair.IntervalModel.NormalConjugation
