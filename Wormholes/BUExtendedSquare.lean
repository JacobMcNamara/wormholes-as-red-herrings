module

public import Wormholes.BUExtendedFunctor

/-!
# Transport of commutative diagrams by the Hilbert space functor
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
    partitionFunction traceFolds) {cylinders : bordisms.CylinderSemigroup}

variable {U : CBU.{w} bordisms partitionFunction traceFolds}

local notation "𝒵map" => extendedMap sectors cylinders
local notation "𝒵obj" => extendedSpace sectors cylinders

attribute [local irreducible] extendedMap

theorem extendedMap_square (f : X ⟶ Y) (g : Y ⟶ V) (u : X ⟶ U) (v : U ⟶ V)
    (h : f ≫ g = u ≫ v) (x : 𝒵obj X) :
    𝒵map g (𝒵map f x) = 𝒵map v (𝒵map u x) := by
  rw [← ContinuousLinearMap.comp_apply, ← extendedMap_comp, h, extendedMap_comp,
    ContinuousLinearMap.comp_apply]

theorem extendedMap_triangle (f : X ⟶ Y) (g : Y ⟶ V) (u : X ⟶ V)
    (h : f ≫ g = u) (x : 𝒵obj X) :
    𝒵map g (𝒵map f x) = 𝒵map u x := by
  rw [← ContinuousLinearMap.comp_apply, ← extendedMap_comp, h]

theorem extendedMap_iso_injective (i : X ≅ Y) : Function.Injective (𝒵map i.hom) := by
  have h : Function.LeftInverse (𝒵map i.inv) (𝒵map i.hom) := by
    intro x
    rw [← ContinuousLinearMap.comp_apply, ← extendedMap_comp, Iso.hom_inv_id, extendedMap_id]
    rfl
  exact h.injective

end Wormholes.TracePairingData.CBU
