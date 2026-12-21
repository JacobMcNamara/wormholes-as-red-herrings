module

public import Wormholes.FiberMap
public import Wormholes.UnitArrows

/-!
# Evolution of states under arbitrary bordisms
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds}


open CategoryTheory Matrix
open scoped Kronecker
open scoped Classical

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 600000

open BoundaryOps.SymmetricLaws

namespace SectorRepresentatives
variable (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (cylinders :
  bordisms.CylinderSemigroup)
  {A B C : Obj} {i j : sectors.Index} {X Y : ProjectorImage bordisms partitionFunction traceFolds}

/-- Postcompose simultaneously on all simple columns. -/
def fiberOp (f : bordisms.Hom A B) : sectors.extendedHilbert cylinders A →L[ℂ] sectors.extendedHilbert
    cylinders B :=
  sectors.fiberMap cylinders (regularL partitionFunction traceFolds (bordisms.ket partitionFunction f))
    (regularL_inBicommutant partitionFunction traceFolds _)

theorem fiberOp_comp (g : bordisms.Hom B C) (f : bordisms.Hom A B) :
    sectors.fiberOp cylinders (bordisms.comp g f) = (sectors.fiberOp cylinders g).comp (sectors.fiberOp
      cylinders f) := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext d
  apply Subtype.ext
  exact DFunLike.congr_fun (left_comp partitionFunction traceFolds (sectors.rep d.1).obj g f) (x d).val

theorem fiberOp_adjoint (f : bordisms.Hom A B) :
    sectors.fiberOp cylinders (bordisms.dag f) = (sectors.fiberOp cylinders f).adjoint := by
  rw [fiberOp, fiberOp, sectors.fiberMap_adjoint]
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext d
  apply Subtype.ext
  exact DFunLike.congr_fun (left_adjoint partitionFunction traceFolds (sectors.rep d.1).obj f).symm (x d).val

theorem fiberOp_scalar (spatial : bordisms.SpatialData) (f : bordisms.Hom spatial.empty spatial.empty) :
    sectors.fiberOp cylinders f = partitionFunction.ζ (spatial.closed f) • ContinuousLinearMap.id ℂ
      (sectors.extendedHilbert cylinders spatial.empty) := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext d
  apply Subtype.ext
  change compose partitionFunction traceFolds _ spatial.empty spatial.empty (bordisms.ket partitionFunction f)
    (x d).val =
    partitionFunction.ζ (spatial.closed f) • (x d).val
  rw [spatial.ket_closed_eq, map_smul, smul_apply]
  exact congrArg (partitionFunction.ζ (spatial.closed f) • ·) (spatial.unit_left partitionFunction traceFolds
    (x d).val)

end SectorRepresentatives
end Wormholes.TracePairingData
