module

public import Wormholes.BUTraceSum
public import Wormholes.BUTensorWeakSum
public import Wormholes.BUTensorGlue
public import Wormholes.BUBarNormal
public import Wormholes.BUFiniteResolution

/-!
# Expansion of dimension under tensor product and conjugation

Separate normality suffices for each of the expansions. All sums
are taken in the extended nonnegative reals.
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

namespace SectorResolution

theorem dimension_tensor_left (d : SectorResolution X) (Y : CBU.{w} bordisms partitionFunction traceFolds) :
    dimension cylinders (X ⊠ Y) =
      ∑' i : d.occurrences, dimension cylinders (ofProjector.{w} i.val.obj ⊠ Y) := by
  refine dimension_of_decomposition cylinders
    (Y := fun i : d.occurrences => ofProjector.{w} i.val.obj ⊠ Y)
    (fun i => i.val.inclusion ⊠ₘ 𝟙 Y) ?_ ?_
  · intro i
    rw [← tensorMap_dagger, dagger_id, ← tensorMap_comp, i.val.isometry,
      Category.id_comp, tensorMap_id]
  · have h := hasSum_tensorMap_left symmetricLaws.ketBoundaryIsos.partialComposition cylinders
      symmetricLaws.tensorGlue (𝟙 Y) d.normal
    simpa only [← tensorMap_dagger, dagger_id, ← tensorMap_comp, Category.id_comp,
      tensorMap_id, SectorIn.range] using h

theorem dimension_tensor_right (X : CBU.{w} bordisms partitionFunction traceFolds) (d : SectorResolution Y) :
    dimension cylinders (X ⊠ Y) =
      ∑' i : d.occurrences, dimension cylinders (X ⊠ ofProjector.{w} i.val.obj) := by
  refine dimension_of_decomposition cylinders
    (Y := fun i : d.occurrences => X ⊠ ofProjector.{w} i.val.obj)
    (fun i => 𝟙 X ⊠ₘ i.val.inclusion) ?_ ?_
  · intro i
    rw [← tensorMap_dagger, dagger_id, ← tensorMap_comp, i.val.isometry,
      Category.id_comp, tensorMap_id]
  · have h := hasSum_tensorMap_right symmetricLaws.ketBoundaryIsos.partialComposition cylinders
      symmetricLaws.tensorGlue (𝟙 X) d.normal
    simpa only [← tensorMap_dagger, dagger_id, ← tensorMap_comp, Category.id_comp,
      tensorMap_id, SectorIn.range] using h

theorem bar_normal (d : SectorResolution X) :
    HasSum (fun i : d.occurrences => weak (dagger (barMap symmetricLaws unitorLaws i.val.inclusion) ≫
      barMap symmetricLaws unitorLaws i.val.inclusion))
      (weak (𝟙 (barObject symmetricLaws unitorLaws X))) := by
  apply hasSum_weak_iff_weak_sum.mpr
  have h := tendsto_barMap symmetricLaws unitorLaws (hasSum_weak_iff_weak_sum.mp d.normal)
  have he (s : Finset d.occurrences) :
      barMap symmetricLaws unitorLaws (∑ i ∈ s, i.val.range) = ∑ i ∈ s, barMap symmetricLaws unitorLaws
        i.val.range :=
    map_sum (barHomEquiv symmetricLaws unitorLaws X X) (fun i : d.occurrences => i.val.range) s
  simp only [he, barMap_id] at h
  simpa only [SectorIn.range, barMap_comp, barMap_dagger] using h

theorem dimension_bar_sum (d : SectorResolution X) :
    dimension cylinders (barObject symmetricLaws unitorLaws X) =
      ∑' i : d.occurrences, dimension cylinders (barObject symmetricLaws unitorLaws (ofProjector.{w}
        i.val.obj)) :=
  dimension_of_decomposition cylinders
    (Y := fun i : d.occurrences => barObject symmetricLaws unitorLaws (ofProjector.{w} i.val.obj))
    (fun i => barMap symmetricLaws unitorLaws i.val.inclusion) (d.bar_isometry symmetricLaws unitorLaws)
      (d.bar_normal symmetricLaws unitorLaws)

end SectorResolution

end Wormholes.TracePairingData.CBU
