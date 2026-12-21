module

public import Wormholes.BUExtendedSpace
public import Wormholes.BUBlockNorm

/-!
# The underlying Hilbert space functor on the full completion

The norm is recovered on individual coordinates, since every simple
sector has at least one copy. In particular the action is faithful
even on arbitrary sums and their projection images.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 50000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y V : CBU.{w} bordisms partitionFunction traceFolds} (sectors : SectorRepresentatives bordisms
    partitionFunction traceFolds) (cylinders : bordisms.CylinderSemigroup)

theorem extendedMap_id (X : CBU.{w} bordisms partitionFunction traceFolds) :
    extendedMap sectors cylinders (𝟙 X) = ContinuousLinearMap.id ℂ _ := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext d
  rw [extendedMap_apply, sectorMap_id]
  rfl

theorem extendedMap_comp (f : X ⟶ Y) (g : Y ⟶ V) :
    extendedMap sectors cylinders (f ≫ g) = (extendedMap sectors cylinders g).comp (extendedMap sectors
      cylinders f) := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext d
  rw [extendedMap_apply, sectorMap_comp]
  rfl

theorem extendedMap_add (f g : X ⟶ Y) :
    extendedMap sectors cylinders (f + g) = extendedMap sectors cylinders f + extendedMap sectors cylinders
      g := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext d
  rw [extendedMap_apply, sectorMap_add]
  rfl

theorem extendedMap_smul (c : ℂ) (f : X ⟶ Y) :
    extendedMap sectors cylinders (c • f) = c • extendedMap sectors cylinders f := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext d
  rw [extendedMap_apply, sectorMap_smul]
  rfl

theorem extendedMap_dagger (f : X ⟶ Y) :
    extendedMap sectors cylinders (dagger f) = (extendedMap sectors cylinders f).adjoint := by
  unfold extendedMap
  rw [lpMap_adjoint]
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext d
  rw [lpMap_apply, lpMap_apply, sectorMap_dagger]

theorem sectorMap_norm_le_extended (i : sectors.Index) (f : X ⟶ Y) :
    ‖sectorMap sectors cylinders i f‖ ≤ ‖extendedMap sectors cylinders f‖ := by
  let d : sectors.SectorFiberIndex cylinders := ⟨i, ⟨0, sectors.d_pos cylinders i⟩⟩
  apply ContinuousLinearMap.opNorm_le_bound (sectorMap sectors cylinders i f)
    (norm_nonneg (extendedMap sectors cylinders f))
  intro x
  have h := (extendedMap sectors cylinders f).le_opNorm (lp.single 2 d x)
  rw [extendedMap_single, lp.norm_single (by norm_num), lp.norm_single (by norm_num)] at h
  exact h

theorem extendedMap_norm (f : X ⟶ Y) :
    ‖extendedMap sectors cylinders f‖ = ‖f‖ :=
  le_antisymm (extendedMap_norm_le sectors cylinders f)
    (norm_le_of_blocks sectors cylinders f (norm_nonneg (extendedMap sectors cylinders f)) (fun i =>
      sectorMap_norm_le_extended sectors cylinders i f))

def extendedHom (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    (X ⟶ Y) →ₗᵢ[ℂ] (extendedSpace sectors cylinders X →L[ℂ] extendedSpace sectors cylinders Y) where
  toFun := extendedMap sectors cylinders
  map_add' := extendedMap_add sectors cylinders
  map_smul' := extendedMap_smul sectors cylinders
  norm_map' := extendedMap_norm sectors cylinders

def extendedFunctor : CBU.{w} bordisms partitionFunction traceFolds ⥤ HilbertObject where
  obj X := ⟨extendedSpace sectors cylinders X⟩
  map := extendedMap sectors cylinders
  map_id := extendedMap_id sectors cylinders
  map_comp := extendedMap_comp sectors cylinders

instance extendedFunctor_additive : (extendedFunctor.{w} sectors cylinders).Additive where
  map_add := by intro X Y f g; exact extendedMap_add sectors cylinders f g

instance extendedFunctor_linear : Functor.Linear ℂ (extendedFunctor.{w} sectors cylinders) where
  map_smul f c := extendedMap_smul sectors cylinders c f

instance extendedFunctor_faithful : (extendedFunctor.{w} sectors cylinders).Faithful where
  map_injective {X Y} := (extendedHom sectors cylinders X Y).injective

theorem extendedFunctor_dagger (f : X ⟶ Y) :
    (extendedFunctor sectors cylinders).map (dagger f) = HilbertObject.dagger ((extendedFunctor sectors
      cylinders).map f) :=
  extendedMap_dagger sectors cylinders f

end Wormholes.TracePairingData.CBU
