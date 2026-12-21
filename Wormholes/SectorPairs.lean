module

public import Wormholes.SchurMoment
public import Wormholes.GramBlocks

/-! # The paired slices of simple sectors and their mixed moments -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace Wormholes.TracePairingData
universe h h'
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}

set_option synthInstance.maxHeartbeats 25000
set_option maxHeartbeats 800000

namespace Realization
variable {identities : AnalyticData kets} (𝒵₁ : Realization.{h} identities partitionFunction)
  (𝒵₂ : Realization.{h'} identities partitionFunction)
  {A B C : Obj}


/-- Resolve the normed instances with independent source and target
universes, also when the two realizations happen to coincide. -/
local instance sectPairSpaceGroup : NormedAddCommGroup (𝒵₁.NatSpace 𝒵₂) := by infer_instance
local instance sectPairSpaceNormed : NormedSpace ℂ (𝒵₁.NatSpace 𝒵₂) := by infer_instance

local instance sectPairModule : Module ℂ (𝒵₁.NatSpace 𝒵₂) :=
  Submodule.module (𝒵₁.naturalSubmodule 𝒵₂)

local instance sectPairMulAction : MulAction ℂ (𝒵₁.NatSpace 𝒵₂) :=
  (Submodule.module (𝒵₁.naturalSubmodule 𝒵₂)).toDistribMulAction.toMulAction


variable (sectors : SectorRepresentatives bordisms partitionFunction identities.traceFolds)

abbrev SectorVector := Σ i : sectors.Index, 𝒵₁.sectorFiber sectors i

def sectorPair (a : 𝒵₁.SectorVector sectors) : 𝒵₁.EndNat 𝒵₁ × 𝒵₁.EndNat 𝒵₁ :=
  (𝒵₁.slice 𝒵₁ a.2.val a.2.val,
    𝒵₁.slice 𝒵₁ (𝒵₁.𝒯 _ a.2.val) (𝒵₁.𝒯 _ a.2.val))

theorem sector_fixedByHSProjector (a : 𝒵₁.SectorVector sectors) :
    𝒵₁.FixedByHSProjector (sectors.rep a.1).obj a.2.val :=
  𝒵₁.fixedByHSProjector_of_fixedByMinimalProjector _ _ ⟨_, sectors.minimal a.1, projSpace_fixed _ a.2⟩

theorem sectorPair_commute (a : 𝒵₁.SectorVector sectors) :
    Commute (𝒵₁.sectorPair sectors a).1 (𝒵₁.sectorPair sectors a).2 :=
  𝒵₁.slice_commute 𝒵₁ _ _ _ _

def sectorMoment (a b : 𝒵₁.SectorVector sectors) : ℝ :=
  (𝒵₁.momentAtUnit ((𝒵₁.sectorPair sectors a).2 * (𝒵₁.sectorPair sectors b).1)).re

theorem sectorMoment_same (i : sectors.Index) (x y : 𝒵₁.sectorFiber sectors i) :
    𝒵₁.sectorMoment sectors ⟨i, x⟩ ⟨i, y⟩ =
      (Module.finrank ℂ (𝒵₁.sectorFiber sectors i) : ℝ)⁻¹ * ‖inner ℂ x y‖ ^ 2 := by
  unfold sectorMoment sectorPair
  dsimp only
  rw [𝒵₁.momentAtUnit_sectors_eq, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
    Complex.ofReal_re, div_eq_inv_mul]

theorem sectorMoment_diff (i j : sectors.Index) (hij : i ≠ j) (x : 𝒵₁.sectorFiber sectors i)
    (y : 𝒵₁.sectorFiber sectors j) :
    𝒵₁.sectorMoment sectors ⟨i, x⟩ ⟨j, y⟩ = 0 := by
  unfold sectorMoment sectorPair
  dsimp only
  rw [𝒵₁.momentAtUnit_sectors_ne sectors i j hij]
  rfl

theorem sectorMoment_symm (a b : 𝒵₁.SectorVector sectors) :
    𝒵₁.sectorMoment sectors a b = 𝒵₁.sectorMoment sectors b a := by
  obtain ⟨i, x⟩ := a
  obtain ⟨j, y⟩ := b
  by_cases e : i = j
  · subst j
    rw [𝒵₁.sectorMoment_same, 𝒵₁.sectorMoment_same, norm_inner_symm]
  · rw [𝒵₁.sectorMoment_diff sectors i j e, 𝒵₁.sectorMoment_diff sectors j i (Ne.symm e)]

theorem sectorMoment_nonneg (s : Finset (𝒵₁.SectorVector sectors)) (c : 𝒵₁.SectorVector sectors → ℝ) :
    0 ≤ ∑ a ∈ s, ∑ b ∈ s, c a * c b * 𝒵₁.sectorMoment sectors a b := by
  let := 𝒵₁.sector_finite sectors
  exact gramBlocks_nonneg (V := 𝒵₁.sectorFiber sectors) (𝒵₁.sectorMoment sectors)
    (fun i => (Module.finrank ℂ (𝒵₁.sectorFiber sectors i) : ℝ)⁻¹) (fun _ => by positivity)
    (𝒵₁.sectorMoment_same sectors) (𝒵₁.sectorMoment_diff sectors) s c


end Realization
end Wormholes.TracePairingData
