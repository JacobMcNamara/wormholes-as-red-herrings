module

public import Wormholes.BUEvAdjointSum

/-!
# Trace using ev_X† on a direct sum of simple objects

Orthogonality of the summand inclusions removes the cross terms.
Contracting with ev_X† and ev_X gives the sum of the contractions
on the individual summands.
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

/-- Expand the conjugate-first contraction in the two sector indices. -/
theorem evAdjointSum_contraction (d : SectorResolution X) [Fintype d.occurrences]
    (c : ∀ i : d.occurrences, tensorUnit spatial partitionFunction traceFolds ⟶
      barObject symmetricLaws unitorLaws (ofProjector.{w} i.val.obj) ⊠ ofProjector i.val.obj)
    (g : barObject symmetricLaws unitorLaws X ⟶ barObject symmetricLaws unitorLaws X) (f : X ⟶ X) :
    d.evAdjointSum symmetricLaws unitorLaws c ≫ (g ⊠ₘ f) ≫ dagger (d.evAdjointSum symmetricLaws unitorLaws c) =
      ∑ i : d.occurrences, ∑ j : d.occurrences, c i ≫
        ((barMap symmetricLaws unitorLaws i.val.inclusion ≫ g ≫ dagger (barMap symmetricLaws unitorLaws
          j.val.inclusion)) ⊠ₘ
          (i.val.inclusion ≫ f ≫ dagger j.val.inclusion)) ≫ dagger (c j) := by
  have hd : dagger (d.evAdjointSum symmetricLaws unitorLaws c) =
      ∑ j : d.occurrences, dagger (c j ≫ (barMap symmetricLaws unitorLaws j.val.inclusion ⊠ₘ j.val.inclusion)) :=
    map_sum (daggerEquiv (tensorUnit spatial partitionFunction traceFolds)
      (barObject symmetricLaws unitorLaws X ⊠ X))
      (fun j : d.occurrences => c j ≫ (barMap symmetricLaws unitorLaws j.val.inclusion ⊠ₘ j.val.inclusion))
        Finset.univ
  rw [hd, evAdjointSum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Preadditive.comp_sum, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dagger_comp, ← tensorMap_dagger]
  simp only [tensorMap_comp, Category.assoc]

/-- With the identity on the conjugate factor only the diagonal terms remain. -/
theorem evAdjointSum_trace (d : SectorResolution X) [Fintype d.occurrences]
    (c : ∀ i : d.occurrences, tensorUnit spatial partitionFunction traceFolds ⟶
      barObject symmetricLaws unitorLaws (ofProjector.{w} i.val.obj) ⊠ ofProjector i.val.obj)
    (f : X ⟶ X) :
    d.evAdjointSum symmetricLaws unitorLaws c ≫ (𝟙 _ ⊠ₘ f) ≫ dagger (d.evAdjointSum symmetricLaws unitorLaws c) =
      ∑ i : d.occurrences, c i ≫ (𝟙 _ ⊠ₘ (i.val.inclusion ≫ f ≫ dagger i.val.inclusion)) ≫ dagger (c i) := by
  rw [evAdjointSum_contraction]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [Category.id_comp, d.bar_isometry]
  · intro j _ hji
    rw [Category.id_comp, d.bar_orthogonal symmetricLaws unitorLaws hji.symm, tensorMap_zero_left,
      Limits.zero_comp, Limits.comp_zero]

end Wormholes.TracePairingData.CBU.SectorResolution
