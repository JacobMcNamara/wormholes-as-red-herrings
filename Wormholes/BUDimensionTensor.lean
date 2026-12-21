module

public import Wormholes.BUDimensionDistribution
public import Wormholes.BURepresentedDimension
public import Wormholes.BUBarSector

/-!
# Multiplicativity and conjugation invariance of categorical dimension

First resolve each tensor factor. On each pair of summands the trace
of the identity is the squared norm of the representing ket, so the
product formula is geometric. The extended sums require no assumption
that either factor has finite dimension.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws)
  {A B V A' B' V' : ProjectorImage bordisms partitionFunction traceFolds}
  {X Y W X' Y' W' : CBU.{w} bordisms partitionFunction traceFolds}

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

theorem dimension_tensor (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    dimension cylinders (X ⊠ Y) = dimension cylinders X * dimension cylinders Y := by
  obtain ⟨d⟩ := atomic cylinders X
  obtain ⟨e⟩ := atomic cylinders Y
  rw [d.dimension_tensor_left symmetricLaws Y, dimension_eq_tsum cylinders d, dimension_eq_tsum cylinders e,
    ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro i
  rw [e.dimension_tensor_right symmetricLaws, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro j
  rw [dimension_tensor_hsProjector symmetricLaws (i.val.obj.hsProjector cylinders i.val.minimal)
    (j.val.obj.hsProjector cylinders j.val.minimal), dimension_sector cylinders i.val.minimal,
      dimension_sector cylinders j.val.minimal]
  rfl

theorem dimension_bar (X : CBU.{w} bordisms partitionFunction traceFolds) :
    dimension cylinders (barObject symmetricLaws unitorLaws X) = dimension cylinders X := by
  obtain ⟨d⟩ := atomic cylinders X
  rw [d.dimension_bar_sum symmetricLaws unitorLaws, dimension_eq_tsum cylinders d]
  apply tsum_congr
  intro i
  let a := i.val.obj.hsProjector cylinders i.val.minimal
  rw [barObject_ofProjector symmetricLaws unitorLaws a, dimension_sector cylinders (symmetricLaws.dual_sector
    a i.val.minimal),
    symmetricLaws.dual_dimension a i.val.minimal]
  rfl

end Wormholes.TracePairingData.CBU
