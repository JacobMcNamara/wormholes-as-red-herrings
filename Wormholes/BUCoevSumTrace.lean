module

public import Wormholes.BUCoevSum

/-!
# Contractions of finite sums of sector coevaluations

Expanding the sum and its adjoint gives two matrix indices. When one
tensor leg is the identity, orthogonality on that leg leaves only the
diagonal compressions of the operator on the other leg.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU.SectorResolution

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 60000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws)
  {X : CBU.{w} bordisms partitionFunction traceFolds}

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

/-- Expand a contraction with operators on both legs in sector matrix entries. -/
theorem coevSum_contraction (d : SectorResolution X) [Fintype d.occurrences]
    (c : ∀ i : d.occurrences, tensorUnit spatial partitionFunction traceFolds ⟶
      ofProjector.{w} i.val.obj ⊠ barObject symmetricLaws unitorLaws (ofProjector i.val.obj))
    (f : X ⟶ X) (g : barObject symmetricLaws unitorLaws X ⟶ barObject symmetricLaws unitorLaws X) :
    d.coevSum symmetricLaws unitorLaws c ≫ (f ⊠ₘ g) ≫ dagger (d.coevSum symmetricLaws unitorLaws c) =
      ∑ i : d.occurrences, ∑ j : d.occurrences, c i ≫
        ((i.val.inclusion ≫ f ≫ dagger j.val.inclusion) ⊠ₘ
          (barMap symmetricLaws unitorLaws i.val.inclusion ≫ g ≫ dagger (barMap symmetricLaws unitorLaws
            j.val.inclusion))) ≫ dagger (c j) := by
  have hd : dagger (d.coevSum symmetricLaws unitorLaws c) =
      ∑ j : d.occurrences, dagger (c j ≫ (j.val.inclusion ⊠ₘ barMap symmetricLaws unitorLaws j.val.inclusion)) :=
    map_sum (daggerEquiv (tensorUnit spatial partitionFunction traceFolds)
      (X ⊠ barObject symmetricLaws unitorLaws X))
      (fun j : d.occurrences => c j ≫ (j.val.inclusion ⊠ₘ barMap symmetricLaws unitorLaws j.val.inclusion))
        Finset.univ
  rw [hd, coevSum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Preadditive.comp_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dagger_comp, ← tensorMap_dagger]
  simp only [tensorMap_comp, Category.assoc]

/-- Orthogonality of the conjugate inclusions selects the diagonal on the first leg. -/
theorem coevSum_trace (d : SectorResolution X) [Fintype d.occurrences]
    (c : ∀ i : d.occurrences, tensorUnit spatial partitionFunction traceFolds ⟶
      ofProjector.{w} i.val.obj ⊠ barObject symmetricLaws unitorLaws (ofProjector i.val.obj))
    (f : X ⟶ X) :
    d.coevSum symmetricLaws unitorLaws c ≫ (f ⊠ₘ 𝟙 _) ≫ dagger (d.coevSum symmetricLaws unitorLaws c) =
      ∑ i : d.occurrences, c i ≫ ((i.val.inclusion ≫ f ≫ dagger i.val.inclusion) ⊠ₘ 𝟙 _) ≫ dagger (c i) := by
  rw [coevSum_contraction]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [Category.id_comp, d.bar_isometry]
  · intro j _ hji
    rw [Category.id_comp, d.bar_orthogonal symmetricLaws unitorLaws hji.symm, tensorMap_zero_right,
      Limits.zero_comp, Limits.comp_zero]

/-- Orthogonality of the original inclusions selects the diagonal on the conjugate leg. -/
theorem coevSum_trace_bar (d : SectorResolution X) [Fintype d.occurrences]
    (c : ∀ i : d.occurrences, tensorUnit spatial partitionFunction traceFolds ⟶
      ofProjector.{w} i.val.obj ⊠ barObject symmetricLaws unitorLaws (ofProjector i.val.obj))
    (g : barObject symmetricLaws unitorLaws X ⟶ barObject symmetricLaws unitorLaws X) :
    d.coevSum symmetricLaws unitorLaws c ≫ (𝟙 _ ⊠ₘ g) ≫ dagger (d.coevSum symmetricLaws unitorLaws c) =
      ∑ i : d.occurrences, c i ≫
        (𝟙 _ ⊠ₘ (barMap symmetricLaws unitorLaws i.val.inclusion ≫ g ≫ dagger (barMap symmetricLaws unitorLaws
          i.val.inclusion))) ≫ dagger (c i) := by
  rw [coevSum_contraction]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [Category.id_comp, i.val.isometry]
  · intro j _ hji
    have ho : i.val.inclusion ≫ dagger j.val.inclusion = 0 :=
      d.orthogonal i.property j.property (fun h => hji.symm (Subtype.ext h))
    rw [Category.id_comp, ho, tensorMap_zero_left, Limits.zero_comp, Limits.comp_zero]

end Wormholes.TracePairingData.CBU.SectorResolution
