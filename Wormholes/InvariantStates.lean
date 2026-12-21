module

public import Wormholes.TensoratorDisplacement
public import Wormholes.SliceDualTensor
public import Wormholes.SectorSpan
public import Wormholes.FunctionalAtUnit

/-!
# The invariant states of a theory with partition function ζ

To prove Theorem 1.1(c) we use the spectral criterion
`invariantStates_iff_spectrum`. For μ ≠ ∅ and nonzero x ∈ 𝒵(μ),
positivity of the moments and Schur orthogonality rule out the
singleton {‖x‖²} as the spectrum of `slice x x`. Consequently the
G-invariant subspace is the closed span of manifold states.
The criterion using ‖g_μ x − x‖ is a corollary.
-/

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
local instance invMomSpaceGroup : NormedAddCommGroup (𝒵₁.NatSpace 𝒵₂) := by infer_instance
local instance invMomSpaceNormed : NormedSpace ℂ (𝒵₁.NatSpace 𝒵₂) := by infer_instance

local instance invMomModule : Module ℂ (𝒵₁.NatSpace 𝒵₂) :=
  Submodule.module (𝒵₁.naturalSubmodule 𝒵₂)

local instance invMomMulAction : MulAction ℂ (𝒵₁.NatSpace 𝒵₂) :=
  (Submodule.module (𝒵₁.naturalSubmodule 𝒵₂)).toDistribMulAction.toMulAction

local instance invMomNorm : Norm (𝒵₁.NatSpace 𝒵₂) := by infer_instance
local instance invMomEndGroup : NormedAddCommGroup (𝒵₁.EndNat 𝒵₂) := by infer_instance
local instance invMomEndAddMonoid : AddCommMonoid (𝒵₁.EndNat 𝒵₂) :=
  (invMomEndGroup 𝒵₁ 𝒵₂).toAddCommGroup.toAddCommMonoid
local instance invMomEndRing : Ring (𝒵₁.EndNat 𝒵₂) := by infer_instance
local instance invMomEndNorm : Norm (𝒵₁.EndNat 𝒵₂) := by infer_instance

local instance invMomEndTop : TopologicalSpace (𝒵₁.EndNat 𝒵₂) := by infer_instance

local instance invMomEndNSp : NormedSpace ℂ (𝒵₁.EndNat 𝒵₂) := by infer_instance
local instance invMomEndMod : Module ℂ (𝒵₁.EndNat 𝒵₂) := (invMomEndNSp 𝒵₁ 𝒵₂).toModule
local instance invMomEndAct : MulAction ℂ (𝒵₁.EndNat 𝒵₂) :=
  (invMomEndMod 𝒵₁ 𝒵₂).toDistribMulAction.toMulAction
local instance invMomAlg : Algebra ℝ (𝒵₁.EndNat 𝒵₂) := endRealAlgebra _

variable (sectors : SectorRepresentatives bordisms partitionFunction identities.traceFolds)

theorem sectorPair_product (a b : 𝒵₁.SectorVector sectors) :
    𝒵₁.sectorPair sectors a * 𝒵₁.sectorPair sectors b ∈ pairSpan (𝒵₁.sectorPair sectors) := by
  have ha := 𝒵₁.sector_fixedByHSProjector sectors a
  have hb := 𝒵₁.sector_fixedByHSProjector sectors b
  have h := 𝒵₁.fixedByHSProjector_pair_mem sectors _ _ (𝒵₁.fixedByHSProjector_pure _ _ _ _ ha hb)
  rw [𝒵₁.slice_tensor, 𝒵₁.slice_conjugate_tensor _ _ ha hb,
    (𝒵₁.slice_commute 𝒵₁ b.2.val b.2.val a.2.val a.2.val).eq] at h
  exact h


theorem nonunit_sector_spectrum
    (i : sectors.Index) (hi : i ≠ sectors.unitIndex spatial) (x : 𝒵₁.sectorFiber sectors i) (hx : x ≠ 0) :
    operatorSpectrum (𝒵₁.slice 𝒵₁ x.val x.val) ≠ {inner ℂ x.val x.val} := by
  have hv : x.val ≠ 0 := fun h => hx (Subtype.ext h)
  have he : inner ℂ x.val x.val = ((‖x.val‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    simp
  rw [he]
  exact spectrum_ne_singleton_of_pairs (𝒵₁.sectorPair sectors)
    (𝒵₁.sectorPair_unit sectors) (𝒵₁.sectorPair_product sectors) 𝒵₁.functionalAtUnit
    𝒵₁.momentAtUnit_norm_le 𝒵₁.momentAtUnit_one (𝒵₁.sectorMoment_symm sectors)
    (𝒵₁.sectorMoment_nonneg sectors) ⟨i, x⟩ (𝒵₁.sectorPair_reverse sectors ⟨i, x⟩)
    (𝒵₁.sectorPair_commute sectors ⟨i, x⟩) (𝒵₁.momentAtUnit_nonunit sectors i hi x)
    _ (sq_pos_of_pos (norm_pos_iff.mpr hv))

/-- The full symmetry group is compact Hausdorff. The closed span of
the states M̂(1) is exactly the invariant subspace. -/
theorem invariantStates : 𝒵₁.InvariantStates := by
  let W₀ := sectorRepresentatives partitionFunction identities.traceFolds cylinders
  exact (𝒵₁.invariantStates_iff_spectrum W₀).mpr (𝒵₁.nonunit_sector_spectrum W₀)

theorem prepared_eq_fixed (B : Obj) :
    preparedSubspace (𝒵₁.evolution.prepare B) = fixedSubspace (𝒵₁.action B) :=
  𝒵₁.invariantStates.2.2.2 B

theorem unitFull (B : Obj) : 𝒵₁.UnitFull identities.traceFolds B :=
  𝒵₁.invariantStates_iff.mp 𝒵₁.invariantStates B

theorem scalar_of_singleton_spectrum (A : Obj) (x : 𝒵₁.evolution.stateSpace A)
    (h : operatorSpectrum (𝒵₁.slice 𝒵₁ x x) = {inner ℂ x x}) :
    𝒵₁.slice 𝒵₁ x x = scaleEnd (𝒵₁.NatSpace 𝒵₁) (inner ℂ x x) :=
  𝒵₁.invariantStates_iff_scalar_of_spectrum.mp 𝒵₁.invariantStates A x h

/-- Deduce the finite solvability condition with bound ‖x‖ from Theorem 1.1(c). -/
theorem componentDisplacement_nonunit (i : sectors.Index) (hi : i ≠ sectors.unitIndex spatial)
    (x : 𝒵₁.sectorFiber sectors i) :
    𝒵₁.ComponentDisplacement sectors i x ‖x‖ :=
  (𝒵₁.invariantStates_iff_componentDisplacement sectors).mp 𝒵₁.invariantStates i hi x

end Realization

theorem AnalyticData.invariance (identities : AnalyticData kets) (partitionFunction :
    PartitionFunction reflection) :
    AnalyticData.Invariance.{h} identities partitionFunction :=
  fun M => M.invariantStates

end Wormholes.TracePairingData
