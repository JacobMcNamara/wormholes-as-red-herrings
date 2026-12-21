module

public import Wormholes.BUYonedaAction

/-!
# Commuting linear actions on the Hilbert overlap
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

theorem pre_id (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    pre sectors cylinders Y (𝟙 X) = ContinuousLinearMap.id ℂ _ := by
  apply ext sectors cylinders
  intro i y x
  rw [pre_pure, incomingMap_id, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply]

theorem post_id (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    post sectors cylinders X (𝟙 Y) = ContinuousLinearMap.id ℂ _ := by
  apply ext sectors cylinders
  intro i y x
  rw [post_pure, sectorMap_id, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply]

theorem pre_comp (Y : CBU.{w} bordisms partitionFunction traceFolds) (f : X ⟶ X') (g : X' ⟶ V) :
    pre sectors cylinders Y (f ≫ g) = (pre sectors cylinders Y f).comp (pre sectors cylinders Y g) := by
  apply ext sectors cylinders
  intro i y x
  rw [pre_pure, incomingMap_comp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    pre_pure, pre_pure]

theorem post_comp (X : CBU.{w} bordisms partitionFunction traceFolds) (f : Y ⟶ Y') (g : Y' ⟶ V) :
    post sectors cylinders X (f ≫ g) = (post sectors cylinders X g).comp (post sectors cylinders X f) := by
  apply ext sectors cylinders
  intro i y x
  rw [post_pure, sectorMap_comp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    post_pure, post_pure]

theorem commute (f : X ⟶ X') (g : Y ⟶ Y') :
    (post sectors cylinders X g).comp (pre sectors cylinders Y f) = (pre sectors cylinders Y' f).comp
      (post sectors cylinders X' g) := by
  apply ext sectors cylinders
  intro i y x
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, pre_pure, post_pure,
    post_pure, pre_pure]

theorem pre_add (Y : CBU.{w} bordisms partitionFunction traceFolds) (f g : X ⟶ X') :
    pre sectors cylinders Y (f + g) = pre sectors cylinders Y f + pre sectors cylinders Y g := by
  apply ext sectors cylinders
  intro i y x
  have h : incomingMap (sector_simple sectors cylinders i) (f + g) x =
      incomingMap (sector_simple sectors cylinders i) f x + incomingMap (sector_simple sectors cylinders i)
        g x :=
    Preadditive.add_comp _ _ _ f g x
  rw [add_apply, pre_pure, pre_pure, pre_pure, h]
  unfold pure
  rw [map_add, lp.single_add]

theorem pre_smul (Y : CBU.{w} bordisms partitionFunction traceFolds) (c : ℂ) (f : X ⟶ X') :
    pre sectors cylinders Y (c • f) = c • pre sectors cylinders Y f := by
  apply ext sectors cylinders
  intro i y x
  have h : incomingMap (sector_simple sectors cylinders i) (c • f) x =
      c • incomingMap (sector_simple sectors cylinders i) f x := Linear.smul_comp _ _ _ c f x
  rw [smul_apply, pre_pure, pre_pure, h]
  unfold pure
  rw [map_smul, lp.single_smul]

theorem post_add (X : CBU.{w} bordisms partitionFunction traceFolds) (f g : Y ⟶ Y') :
    post sectors cylinders X (f + g) = post sectors cylinders X f + post sectors cylinders X g := by
  apply ext sectors cylinders
  intro i y x
  rw [add_apply, post_pure, post_pure, post_pure, sectorMap_add,
    add_apply]
  unfold pure
  rw [map_add, add_apply, lp.single_add]

theorem post_smul (X : CBU.{w} bordisms partitionFunction traceFolds) (c : ℂ) (f : Y ⟶ Y') :
    post sectors cylinders X (c • f) = c • post sectors cylinders X f := by
  apply ext sectors cylinders
  intro i y x
  rw [smul_apply, post_pure, post_pure, sectorMap_smul, smul_apply]
  unfold pure
  rw [map_smul, smul_apply, lp.single_smul]

end Overlap
end Wormholes.TracePairingData.CBU
