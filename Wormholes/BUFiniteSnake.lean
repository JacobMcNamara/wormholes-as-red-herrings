module

public import Wormholes.BUWeakProjectorTest
public import Wormholes.BUSimpleTensorUnit
public import Wormholes.BUFiniteEstimate
public import Wormholes.BUSnakeEstimate
public import Wormholes.BUTensorNormal
public import Wormholes.BUTensorWeakSum

/-!
# Dualizability implies finite sector support with finite multiplicities

The projections onto the individual occurrences tend to zero along the
cofinite filter, even after tensoring with an identity. Testing them on
the coevaluation gives a norm-null family, since the unit is simple.
The snake estimate then bounds every sector projection by a null family.
-/

@[expose] public noncomputable section

open CategoryTheory Filter
open scoped Topology

namespace Wormholes.TracePairingData.CBU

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

theorem finite_of_snake
    (b : tensorUnit spatial partitionFunction traceFolds ⟶ X ⊠ Y) (e : Y ⊠ X ⟶
      tensorUnit spatial partitionFunction traceFolds)
    (hs : (insertL symmetricLaws unitorLaws X).hom ≫ (b ⊠ₘ 𝟙 X) ≫ (tensorAssoc symmetricLaws X Y X).hom ≫
      (𝟙 X ⊠ₘ e) ≫ (insertR symmetricLaws unitorLaws X).inv = 𝟙 X) (d : SectorResolution X) :
    Finite d.occurrences := by
  let p := fun i : d.occurrences => i.val.range ⊠ₘ 𝟙 Y
  have hIdem (i : d.occurrences) : p i ≫ p i = p i := by
    unfold p
    rw [← tensorMap_comp, i.val.idempotent, Category.id_comp]
  have hSelf (i : d.occurrences) : dagger (p i) = p i := by
    unfold p
    rw [← tensorMap_dagger, i.val.self, dagger_id]
  have hp := tendsto_tensorMap_left symmetricLaws.ketBoundaryIsos.partialComposition cylinders
    symmetricLaws.tensorGlue (𝟙 Y) d.tendsto_range
  rw [tensorMap_zero_left] at hp
  have ht := tendsto_norm_comp_projection (tensorUnit_simple cylinders spatial partitionFunction traceFolds)
    b p hIdem hSelf hp
  have hr := ht.const_mul ‖e‖
  rw [mul_zero] at hr
  exact finite_of_sector_bound cylinders d hr (fun i => snake_norm_le symmetricLaws unitorLaws b e hs
    i.val.range)

end Wormholes.TracePairingData.CBU
