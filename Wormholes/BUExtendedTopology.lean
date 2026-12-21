module

public import Wormholes.BUExtendedSpace
public import Wormholes.BUBlockTopology
public import Wormholes.BULpBlockTopology

/-!
# The weak operator topology on the extended Hilbert spaces

An eventual common bound suffices. The backward test uses just one
copy of each simple sector, since the multiplicities of copies are
positive and the action is the same in every copy.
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

open Filter Topology

variable {α : Type*} {ℓ : Filter α} {g : α → (X ⟶ Y)} {f : X ⟶ Y}

theorem tendsto_weak_iff_extended {M : ℝ} (hb : ∀ᶠ a in ℓ, ‖g a‖ ≤ M) :
    Tendsto (fun a => weak (g a)) ℓ (𝓝 (weak f)) ↔
      ∀ (x : extendedSpace sectors cylinders X) (y : extendedSpace sectors cylinders Y),
        Tendsto (fun a => inner ℂ y (extendedMap sectors cylinders (g a) x)) ℓ
          (𝓝 (inner ℂ y (extendedMap sectors cylinders f x))) := by
  let T := fun a (d : sectors.SectorFiberIndex cylinders) => sectorMap sectors cylinders d.1 (g a)
  let U := fun d : sectors.SectorFiberIndex cylinders => sectorMap sectors cylinders d.1 f
  have hT := fun a => extendedMap_bound sectors cylinders (g a)
  have hU := extendedMap_bound sectors cylinders f
  constructor
  · intro h
    refine tendsto_lpMap_of_coeff (ℓ := ℓ) (M := M) T U hT hU ?_ ?_
    · filter_upwards [hb] with a ha d
      exact (sectorMap_norm_le sectors cylinders d.1 (g a)).trans ha
    · exact fun d => tendsto_blockCoeff sectors cylinders h d.1
  · intro h
    apply tendsto_weak_of_blockCoeff sectors cylinders hb
    intro i
    exact tendsto_coeff_of_lpMap (ℓ := ℓ) T U hT hU h ⟨i, ⟨0, sectors.d_pos cylinders i⟩⟩

end Wormholes.TracePairingData.CBU
