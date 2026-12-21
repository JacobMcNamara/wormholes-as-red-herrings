module

public import Wormholes.AntiunitaryHSProjectors
public import Wormholes.SliceConjugation
public import Wormholes.SectorPairs
public import Wormholes.SectorExpansion
public import Wormholes.PairedMoments

/-! # Finite slices belong to the span of representative pairs -/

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
local instance spnSpaceGroup : NormedAddCommGroup (𝒵₁.NatSpace 𝒵₂) := by infer_instance
local instance spnSpaceNormed : NormedSpace ℂ (𝒵₁.NatSpace 𝒵₂) := by infer_instance

local instance spnModule : Module ℂ (𝒵₁.NatSpace 𝒵₂) :=
  Submodule.module (𝒵₁.naturalSubmodule 𝒵₂)

local instance spnMulAction : MulAction ℂ (𝒵₁.NatSpace 𝒵₂) :=
  (Submodule.module (𝒵₁.naturalSubmodule 𝒵₂)).toDistribMulAction.toMulAction

local instance spnNorm : Norm (𝒵₁.NatSpace 𝒵₂) := by infer_instance
local instance spnEndGroup : NormedAddCommGroup (𝒵₁.EndNat 𝒵₂) := by infer_instance
local instance spnEndAddMonoid : AddCommMonoid (𝒵₁.EndNat 𝒵₂) :=
  (spnEndGroup 𝒵₁ 𝒵₂).toAddCommGroup.toAddCommMonoid
local instance spnEndRing : Ring (𝒵₁.EndNat 𝒵₂) := by infer_instance

abbrev endRealAlgebra (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    Algebra ℝ (E →L[ℂ] E) := inferInstance

local instance spnEndAlgebra : Algebra ℝ (𝒵₁.EndNat 𝒵₂) := endRealAlgebra _

variable (sectors : SectorRepresentatives bordisms partitionFunction identities.traceFolds)


theorem fixedByHSProjector_pair_mem (A : Obj) (x : 𝒵₁.evolution.stateSpace A) (hx : 𝒵₁.FixedByHSProjector A x) :
    (𝒵₁.slice 𝒵₁ x x, 𝒵₁.slice 𝒵₁ (𝒵₁.𝒯 A x) (𝒵₁.𝒯 A x)) ∈
      pairSpan (𝒵₁.sectorPair sectors) := by
  obtain ⟨n, i, v, h₁, h₂⟩ := 𝒵₁.slice_sector_expansion sectors A x hx
  have he : (𝒵₁.slice 𝒵₁ x x, 𝒵₁.slice 𝒵₁ (𝒵₁.𝒯 A x) (𝒵₁.𝒯 A x)) =
      ∑ l, 𝒵₁.sectorPair sectors ⟨i l, v l⟩ := by
    apply Prod.ext
    · rw [Prod.fst_sum]
      exact h₁
    · rw [Prod.snd_sum]
      exact h₂
  rw [he]
  exact (pairSpan (𝒵₁.sectorPair sectors)).sum_mem fun _ _ => pairSpan.generator _ _

theorem sectorPair_unit : 1 ∈ pairSpan (𝒵₁.sectorPair sectors) := by
  have h := 𝒵₁.fixedByHSProjector_pair_mem sectors spatial.empty 𝒵₁.evolution.one 𝒵₁.fixedByHSProjector_one
  rw [𝒵₁.slice_unit, 𝒵₁.slice_𝒯_one] at h
  exact h

theorem sectorPair_reverse (a : 𝒵₁.SectorVector sectors) :
    ((𝒵₁.sectorPair sectors a).2, (𝒵₁.sectorPair sectors a).1) ∈ pairSpan (𝒵₁.sectorPair sectors) := by
  have h := 𝒵₁.fixedByHSProjector_pair_mem sectors _ _
    (𝒵₁.fixedByHSProjector_𝒯 _ _ (𝒵₁.sector_fixedByHSProjector sectors a))
  rw [𝒵₁.slice_𝒯_square] at h
  exact h


end Realization
end Wormholes.TracePairingData
