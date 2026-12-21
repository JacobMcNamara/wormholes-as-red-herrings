module

public import Wormholes.BUFiniteResolution
public import Wormholes.BUTensorWeakSum
public import Wormholes.BUTensorCornerUnit

/-!
# Summing ev_X† over a decomposition into simple objects

Include each summand in X and its conjugate in X̄.
The target of the sum is X̄ ⊔ X. The transpose identity on
the summands implies the corresponding identity on X.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU.SectorResolution

set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 60000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y : CBU.{w} bordisms partitionFunction traceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws)

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

/-- Sum the maps ∅ → μ̄ ⊔ μ using the conjugate inclusions on the first factor. -/
def evAdjointSum (d : SectorResolution X) [Fintype d.occurrences]
    (c : ∀ i : d.occurrences,
      tensorUnit spatial partitionFunction traceFolds ⟶ barObject symmetricLaws unitorLaws (ofProjector.{w}
        i.val.obj) ⊠ ofProjector i.val.obj) :
    tensorUnit spatial partitionFunction traceFolds ⟶ barObject symmetricLaws unitorLaws X ⊠ X :=
  ∑ i : d.occurrences, c i ≫ (barMap symmetricLaws unitorLaws i.val.inclusion ⊠ₘ i.val.inclusion)

/-- A sector sliding identity extends to arbitrary arrows between the
two finitely resolved objects. -/
theorem evAdjointSum_slide (d : SectorResolution X) (e : SectorResolution Y)
    [Fintype d.occurrences] [Fintype e.occurrences]
    (c : ∀ i : d.occurrences,
      tensorUnit spatial partitionFunction traceFolds ⟶ barObject symmetricLaws unitorLaws (ofProjector.{w}
        i.val.obj) ⊠ ofProjector i.val.obj)
    (c' : ∀ j : e.occurrences,
      tensorUnit spatial partitionFunction traceFolds ⟶ barObject symmetricLaws unitorLaws (ofProjector.{w}
        j.val.obj) ⊠ ofProjector j.val.obj)
    (h : ∀ (i : d.occurrences) (j : e.occurrences)
      (g : ofProjector.{w} i.val.obj ⟶ ofProjector j.val.obj),
      c i ≫ (𝟙 _ ⊠ₘ g) = c' j ≫ (barMap symmetricLaws unitorLaws (dagger g) ⊠ₘ 𝟙 _))
    (f : X ⟶ Y) :
    d.evAdjointSum symmetricLaws unitorLaws c ≫ (𝟙 _ ⊠ₘ f) =
      e.evAdjointSum symmetricLaws unitorLaws c' ≫ (barMap symmetricLaws unitorLaws (dagger f) ⊠ₘ 𝟙 _) := by
  conv_lhs =>
    rw [← Category.comp_id f, ← e.sum_id, Preadditive.comp_sum, tensorMap_sum_right]
  conv_rhs =>
    rw [← Category.comp_id (barMap symmetricLaws unitorLaws (dagger f)), ← d.sum_bar_id symmetricLaws unitorLaws,
      Preadditive.comp_sum, tensorMap_sum_left]
  simp only [evAdjointSum, Preadditive.sum_comp, Preadditive.comp_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hij := congrArg (fun z => z ≫ (barMap symmetricLaws unitorLaws i.val.inclusion ⊠ₘ j.val.inclusion))
    (h i j (i.val.inclusion ≫ f ≫ dagger j.val.inclusion))
  simpa only [Category.assoc, ← tensorMap_comp, dagger_comp, dagger_dagger,
    barMap_comp, barMap_dagger, Category.id_comp, Category.comp_id] using hij

end Wormholes.TracePairingData.CBU.SectorResolution
