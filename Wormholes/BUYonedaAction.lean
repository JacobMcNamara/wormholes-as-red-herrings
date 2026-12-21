module

public import Wormholes.BUYonedaSimple

/-!
# The two actions on a Hilbert overlap

Precomposition acts on the incoming leg, postcomposition on the outgoing
leg. Both actions preserve the dagger and have operator norm bounded by
the norm of the corresponding arrow.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti
open scoped Classical

namespace Wormholes.TracePairingData.CBU

universe w u v q r
variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData.{u,v,q} Closed Obj} {bordisms : TracePairingData.{u,v,q,r} reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X X' Y Y' V : CBU.{w} bordisms partitionFunction traceFolds} (sectors : SectorRepresentatives bordisms
    partitionFunction traceFolds) (cylinders : bordisms.CylinderSemigroup)

namespace Overlap

set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 60000

theorem pre_bound (Y : CBU.{w} bordisms partitionFunction traceFolds) (f : X ⟶ X') (i : sectors.Index) :
    ‖ContinuousLinearMap.id ℂ (sectorHilbert sectors cylinders i Y)‖ *
      ‖incomingMap (sector_simple sectors cylinders i) f‖ ≤ ‖f‖ :=
  (mul_le_of_le_one_left (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans
    (incomingMap_norm_le _ _)

theorem post_bound (X : CBU.{w} bordisms partitionFunction traceFolds) (g : Y ⟶ Y') (i : sectors.Index) :
    ‖sectorMap sectors cylinders i g‖ * ‖ContinuousLinearMap.id ℂ (incomingSectorHilbert sectors cylinders
      i X)‖ ≤ ‖g‖ :=
  (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans
    (sectorMap_norm_le _ _ _ _)

def pre (Y : CBU.{w} bordisms partitionFunction traceFolds) (f : X ⟶ X') : Overlap sectors cylinders X'
    Y →L[ℂ] Overlap sectors cylinders X Y :=
  tensorFamilyMap (fun i => ContinuousLinearMap.id ℂ (sectorHilbert sectors cylinders i Y))
    (fun i => incomingMap (sector_simple sectors cylinders i) f) (pre_bound sectors cylinders Y f)

def post (X : CBU.{w} bordisms partitionFunction traceFolds) (g : Y ⟶ Y') : Overlap sectors cylinders X
    Y →L[ℂ] Overlap sectors cylinders X Y' :=
  tensorFamilyMap (fun i => sectorMap sectors cylinders i g)
    (fun i => ContinuousLinearMap.id ℂ (incomingSectorHilbert sectors cylinders i X))
      (post_bound sectors cylinders X g)

theorem norm_pre_le (Y : CBU.{w} bordisms partitionFunction traceFolds) (f : X ⟶ X') :
    ‖pre sectors cylinders Y f‖ ≤ ‖f‖ :=
  norm_tensorFamilyMap_le _ _ (pre_bound sectors cylinders Y f) (norm_nonneg _)

theorem norm_post_le (X : CBU.{w} bordisms partitionFunction traceFolds) (g : Y ⟶ Y') :
    ‖post sectors cylinders X g‖ ≤ ‖g‖ :=
  norm_tensorFamilyMap_le _ _ (post_bound sectors cylinders X g) (norm_nonneg _)

theorem pre_pure (f : X ⟶ X') (i : sectors.Index) (y : sectorHilbert sectors cylinders i Y)
    (x : incomingSectorHilbert sectors cylinders i X') :
    pre sectors cylinders Y f (pure sectors cylinders i y x) = pure sectors cylinders i y (incomingMap
      (sector_simple sectors cylinders i) f x) :=
  tensorFamilyMap_pure _ _ (pre_bound sectors cylinders Y f) i y x

theorem post_pure (g : Y ⟶ Y') (i : sectors.Index) (y : sectorHilbert sectors cylinders i Y)
    (x : incomingSectorHilbert sectors cylinders i X) :
    post sectors cylinders X g (pure sectors cylinders i y x) = pure sectors cylinders i (sectorMap sectors
      cylinders i g y) x :=
  tensorFamilyMap_pure _ _ (post_bound sectors cylinders X g) i y x

theorem pre_dagger (Y : CBU.{w} bordisms partitionFunction traceFolds) (f : X ⟶ X') :
    pre sectors cylinders Y (dagger f) = (pre sectors cylinders Y f).adjoint :=
  tensorFamilyMap_adjoint _ _ (pre_bound sectors cylinders Y f) (pre_bound sectors cylinders Y (dagger f))
    (fun _ => ContinuousLinearMap.adjoint_id.symm) (fun _ => incomingMap_dagger _ f)

theorem post_dagger (X : CBU.{w} bordisms partitionFunction traceFolds) (g : Y ⟶ Y') :
    post sectors cylinders X (dagger g) = (post sectors cylinders X g).adjoint :=
  tensorFamilyMap_adjoint _ _ (post_bound sectors cylinders X g) (post_bound sectors cylinders X (dagger g))
    (fun i => sectorMap_dagger sectors cylinders i g) (fun _ => ContinuousLinearMap.adjoint_id.symm)

end Overlap
end Wormholes.TracePairingData.CBU
