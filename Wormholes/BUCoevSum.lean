module

public import Wormholes.BUFiniteResolution
public import Wormholes.BUTensorCornerUnit
public import Wormholes.BUTensorWeakSum

/-!
# Summing coev_X over a decomposition into simple objects

Include each summand in X and its conjugate in X̄.
The target of the sum is X ⊔ X̄. The transpose identity on
the summands implies the corresponding identity on X.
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
  {X Y : CBU.{w} bordisms partitionFunction traceFolds}

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

/-- Sum of the sector coevaluations along a finite resolution and its conjugate. -/
def coevSum (d : SectorResolution X) [Fintype d.occurrences]
    (c : ∀ i : d.occurrences, tensorUnit spatial partitionFunction traceFolds ⟶
      ofProjector.{w} i.val.obj ⊠ barObject symmetricLaws unitorLaws (ofProjector i.val.obj)) :
    tensorUnit spatial partitionFunction traceFolds ⟶ X ⊠ barObject symmetricLaws unitorLaws X :=
  ∑ i : d.occurrences, c i ≫ (i.val.inclusion ⊠ₘ barMap symmetricLaws unitorLaws i.val.inclusion)

/-- Sliding on sector coevaluations suffices for sliding on the resolved objects. -/
theorem coevSum_slide (d : SectorResolution X) (e : SectorResolution Y)
    [Fintype d.occurrences] [Fintype e.occurrences]
    (c : ∀ i : d.occurrences, tensorUnit spatial partitionFunction traceFolds ⟶
      ofProjector.{w} i.val.obj ⊠ barObject symmetricLaws unitorLaws (ofProjector i.val.obj))
    (c' : ∀ j : e.occurrences, tensorUnit spatial partitionFunction traceFolds ⟶
      ofProjector.{w} j.val.obj ⊠ barObject symmetricLaws unitorLaws (ofProjector j.val.obj))
    (h : ∀ (i : d.occurrences) (j : e.occurrences)
      (g : ofProjector.{w} i.val.obj ⟶ ofProjector j.val.obj),
      c i ≫ (g ⊠ₘ 𝟙 _) = c' j ≫ (𝟙 _ ⊠ₘ barMap symmetricLaws unitorLaws (dagger g)))
    (f : X ⟶ Y) :
    d.coevSum symmetricLaws unitorLaws c ≫ (f ⊠ₘ 𝟙 _) = e.coevSum symmetricLaws unitorLaws c' ≫
      (𝟙 _ ⊠ₘ barMap symmetricLaws unitorLaws (dagger f)) := by
  conv_lhs =>
    rw [← Category.comp_id f, ← e.sum_id, Preadditive.comp_sum, tensorMap_sum_left]
  conv_rhs =>
    rw [← Category.comp_id (barMap symmetricLaws unitorLaws (dagger f)), ← d.sum_bar_id symmetricLaws unitorLaws,
      Preadditive.comp_sum, tensorMap_sum_right]
  simp only [coevSum, Preadditive.sum_comp, Preadditive.comp_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hm := congrArg (fun z => z ≫ (j.val.inclusion ⊠ₘ barMap symmetricLaws unitorLaws i.val.inclusion))
    (h i j (i.val.inclusion ≫ f ≫ dagger j.val.inclusion))
  simpa only [Category.assoc, ← tensorMap_comp, Category.comp_id, Category.id_comp,
    dagger_comp, dagger_dagger, barMap_comp, barMap_dagger] using hm

end Wormholes.TracePairingData.CBU.SectorResolution
