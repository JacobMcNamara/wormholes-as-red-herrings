module

public import Wormholes.BUReindexTensor
public import Wormholes.GeometricCoherence
public import Wormholes.BUTensorSumIso
public import Wormholes.BUTensorSumUnit

/-!
# Coherence of the tensor product of Hilbert sums

The two paths in each diagram transport an output coordinate from the same
input coordinate. The geometric coherence laws identify the two boundary
maps acting on that coordinate.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.BUSum

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 60000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (C : boundaryOps.FaithfulCarrier)

local infixr:70 " ⊠ " => tensor disjointUnion
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing

include C

theorem tensorPentagon (W X Y V : BUSum.{w} bordisms partitionFunction traceFolds) :
    (tensorAssoc symmetricLaws W X Y ⊠ₘ 𝟙 V) ≫ tensorAssoc symmetricLaws W (X ⊠ Y) V ≫
      (𝟙 W ⊠ₘ tensorAssoc symmetricLaws X Y V) =
    tensorAssoc symmetricLaws (W ⊠ X) Y V ≫ tensorAssoc symmetricLaws W X (Y ⊠ V) := by
  rw [← reindex_ident symmetricLaws V, ← reindex_ident symmetricLaws W]
  unfold tensorAssoc
  erw [tensorMap_reindex, tensorMap_reindex]
  conv_lhs =>
    rhs
    erw [reindex_comp]
  erw [reindex_comp, reindex_comp]
  apply arrow_ext
  intro A x
  apply lp.ext
  funext p
  rcases p with ⟨i, j, k, l⟩
  exact congrArg (fun u => symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction A u (x (((i,j),k),l)))
    (C.pentagon (W.summand i) (X.summand j) (Y.summand k) (V.summand l)).symm

theorem tensorTriangle (X Y : BUSum.{w} bordisms partitionFunction traceFolds) :
    (insertR symmetricLaws X ⊠ₘ 𝟙 Y) ≫ tensorAssoc symmetricLaws X (tensorUnit spatial partitionFunction
      traceFolds) Y =
      (𝟙 X ⊠ₘ insertL symmetricLaws Y) := by
  unfold insertL insertR tensorAssoc
  rw [← reindex_ident symmetricLaws Y, ← reindex_ident symmetricLaws X]
  erw [tensorMap_reindex, tensorMap_reindex, reindex_comp]
  apply arrow_ext
  intro A x
  apply lp.ext
  funext p
  rcases p with ⟨i, _, j⟩
  exact congrArg (fun u => symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction A u (x (i,j)))
    (C.triangles.middle (X.summand i) (Y.summand j))

theorem tensorSymmetry (X Y : BUSum.{w} bordisms partitionFunction traceFolds) :
    tensorSwap symmetricLaws X Y ≫ tensorSwap symmetricLaws Y X = 𝟙 (X ⊠ Y) := by
  unfold tensorSwap
  rw [← reindex_ident symmetricLaws (X ⊠ Y)]
  erw [reindex_comp]
  apply arrow_ext
  intro A x
  apply lp.ext
  funext p
  rcases p with ⟨i, j⟩
  exact congrArg (fun u => symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction A u (x (i,j)))
    (C.swap_invol (X.summand i) (Y.summand j))

end Wormholes.TracePairingData.BUSum
