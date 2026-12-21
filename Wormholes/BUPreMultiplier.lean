module

public import Wormholes.BUBarRelabel
public import Wormholes.BUBarDoubleFunctor

/-!
# Incoming boundary identifications on the entire regular representation

The incoming relabeling is a bounded element of the right commutant.
This makes its compatibility with arbitrary left multipliers available
without an approximation argument for individual relabelings.
-/

@[expose] public noncomputable section

open CategoryTheory Filter
open scoped Topology

namespace Wormholes.TracePairingData.CBU

open BoundaryOps BoundaryOps.SymmetricLaws

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws) (partitionFunction :
    PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)
  {A B C : Obj}
  {X Y : Obj}

def preFamily (ketBoundaryIsos : boundaryOps.KetBoundaryIsos) (partitionFunction :
    PartitionFunction reflection) (e : boundaryOps.Iso X Y) :
    bordisms.RightFamily partitionFunction Y X :=
  fun B => (preUnitary ketBoundaryIsos partitionFunction e B).toContinuousLinearEquiv.toContinuousLinearMap

theorem preFamily_inCommutant (ketBoundaryIsos : boundaryOps.KetBoundaryIsos) (gluing : boundaryOps.Gluing)
    (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)
      (e : boundaryOps.Iso X Y) :
    InCommutant partitionFunction traceFolds (preFamily ketBoundaryIsos partitionFunction e) := by
  refine ⟨⟨1, fun A => ?_⟩, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    exact ((preUnitary ketBoundaryIsos partitionFunction e A).norm_map x).le
  · intro A B f x
    exact (preUnitary_compose ketBoundaryIsos gluing partitionFunction traceFolds e (bordisms.ket
      partitionFunction f) x).symm

theorem preUnitary_multiplier (ketBoundaryIsos : boundaryOps.KetBoundaryIsos) (gluing : boundaryOps.Gluing)
    (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)
      (e : boundaryOps.Iso X Y)
    (T : vNHom partitionFunction traceFolds A B) (x : bordisms.HSHom partitionFunction X A) :
    preUnitary ketBoundaryIsos partitionFunction e B (T.val X x) =
      T.val Y (preUnitary ketBoundaryIsos partitionFunction e A x) :=
  (T.property.2 (preFamily ketBoundaryIsos partitionFunction e) (preFamily_inCommutant ketBoundaryIsos gluing
    partitionFunction traceFolds e) x).symm

end Wormholes.TracePairingData.CBU
