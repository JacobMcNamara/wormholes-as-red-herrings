module
public import Wormholes.SliceReconstruction
public import Wormholes.PrescribedCharacter
public import Wormholes.SectorAction
public import Wormholes.RepresentativeFixed

/-!
# Spectrum of a slice is exactly the set of unitary comparison coefficients

Every comparison gives a joint eigenvector. Conversely every point of the
spectrum comes from a joint character, and the mixed-duality argument makes
that character a unitary comparison. For a single theory this gives a
spectral test for the fixed-state conclusion on simple summands.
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

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000

namespace Realization
variable {identities : AnalyticData kets} (𝒵₁ : Realization.{h} identities partitionFunction)
  (𝒵₂ : Realization.{h'} identities partitionFunction)
  {A B C : Obj}

/-- Resolve the normed instances with independent source and target
universes, also when the two realizations happen to coincide. -/
local instance natSpaceGroup : NormedAddCommGroup (𝒵₁.NatSpace 𝒵₂) := by infer_instance
local instance natSpaceNormed : NormedSpace ℂ (𝒵₁.NatSpace 𝒵₂) := by infer_instance

local instance spectrumModule : Module ℂ (𝒵₁.NatSpace 𝒵₂) :=
  Submodule.module (𝒵₁.naturalSubmodule 𝒵₂)

local instance spectrumMulAction : MulAction ℂ (𝒵₁.NatSpace 𝒵₂) :=
  (Submodule.module (𝒵₁.naturalSubmodule 𝒵₂)).toDistribMulAction.toMulAction

/-- Ordinary complex spectrum in the Banach algebra of bounded operators. -/
abbrev operatorSpectrum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) : Set ℂ := spectrum ℂ T

private theorem spectral_of_eigenvector {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (T : E →L[ℂ] E) (x : E) (c : ℂ)
    (h : T x = c • x) (hx : x ≠ 0) : c ∈ spectrum ℂ T := by
  intro hc
  rw [spectrum.mem_resolventSet_iff, ContinuousLinearMap.isUnit_iff_bijective] at hc
  apply hx
  apply hc.1
  change (algebraMap ℂ (E →L[ℂ] E) c - T) x = (algebraMap ℂ (E →L[ℂ] E) c - T) 0
  rw [map_zero, sub_apply, h]
  exact sub_self _

def natOfIso (e : 𝒵₁.toQFTWithCylinderIdentities.Iso 𝒵₂.toQFTWithCylinderIdentities) : 𝒵₁.NatSpace 𝒵₂ :=
  𝒵₁.natOfComparison 𝒵₂ ⟨e.app, e.preservesUnit, e.natural⟩

theorem natOfIso_ne_zero (e : 𝒵₁.toQFTWithCylinderIdentities.Iso 𝒵₂.toQFTWithCylinderIdentities) :
    𝒵₁.natOfIso 𝒵₂ e ≠ 0 := by
  intro he
  have h := congrArg (fun T : 𝒵₁.NatSpace 𝒵₂ => T.val spatial.empty 𝒵₁.evolution.one) he
  change e.app spatial.empty 𝒵₁.evolution.one = 0 at h
  rw [e.preservesUnit] at h
  have hn := 𝒵₂.evolution.norm_one
  rw [h, norm_zero] at hn
  exact zero_ne_one hn

theorem slice_eigenvector (e : 𝒵₁.toQFTWithCylinderIdentities.Iso 𝒵₂.toQFTWithCylinderIdentities)
    (x : 𝒵₁.evolution.stateSpace A) (y : 𝒵₂.evolution.stateSpace A) :
    𝒵₁.slice 𝒵₂ x y (𝒵₁.natOfIso 𝒵₂ e) = inner ℂ y (e.app A x) • 𝒵₁.natOfIso 𝒵₂ e := by
  apply 𝒵₁.nat_ext 𝒵₂
  intro B z w
  rw [𝒵₁.slice_inner]
  change inner ℂ (𝒵₂.gradedTensor.pure A B y w) (e.app (disjointUnion.obj A B) (𝒵₁.gradedTensor.pure A B x z)) =
    inner ℂ w (inner ℂ y (e.app A x) • e.app B z)
  rw [e.tensor, 𝒵₂.gradedTensor.pure_inner, inner_smul_right]

theorem spectrum_slice (x : 𝒵₁.evolution.stateSpace A) (y : 𝒵₂.evolution.stateSpace A) :
    operatorSpectrum (𝒵₁.slice 𝒵₂ x y) =
      Set.range (fun e : 𝒵₁.toQFTWithCylinderIdentities.Iso 𝒵₂.toQFTWithCylinderIdentities =>
        inner ℂ y (e.app A x)) := by
  ext c
  constructor
  · intro hc
    obtain ⟨χ, he, hu, hb, hm⟩ :=
      exists_joint_character_at (𝒵₁.SliceSet 𝒵₂) (𝒵₁.sliceSet_commute 𝒵₂)
        (𝒵₁.slice 𝒵₂ x y) ⟨A,x,y,rfl⟩ c hc
    have hχ : 𝒵₁.SliceCharacter 𝒵₂ χ :=
      ⟨hu, hb, fun {A B} a b z w => hm _ ⟨A,a,b,rfl⟩ _ ⟨B,z,w,rfl⟩⟩
    obtain ⟨e, h⟩ := 𝒵₁.iso_of_sliceCharacter 𝒵₂ hχ
    exact ⟨e, (h A x y).trans he⟩
  · rintro ⟨e, rfl⟩
    exact spectral_of_eigenvector _ _ _ (𝒵₁.slice_eigenvector 𝒵₂ e x y) (𝒵₁.natOfIso_ne_zero 𝒵₂ e)

theorem spectrum_self_slice (x y : 𝒵₁.evolution.stateSpace A) :
    operatorSpectrum (𝒵₁.slice 𝒵₁ x y) =
      Set.range (fun g : 𝒵₁.Aut => inner ℂ y (𝒵₁.action A g x)) := by
  rw [𝒵₁.spectrum_slice]
  ext c
  constructor
  · rintro ⟨e,rfl⟩
    exact ⟨𝒵₁.asSymmetry ⟨e.app,e.preservesUnit,e.natural⟩ e.tensor, rfl⟩
  · rintro ⟨g,rfl⟩
    let v := 𝒵₁.intertwinerOfSymmetry g
    exact ⟨⟨v.app,v.preservesUnit,v.natural,𝒵₁.comparison_even 𝒵₁ v,𝒵₁.intertwinerOfSymmetry_tensor g⟩, rfl⟩

private theorem coeff_eq_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u : H ≃ₗᵢ[ℂ] H) (x : H) : inner ℂ x (u x) = inner ℂ x x ↔ u x = x := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have hl := congrArg (starRingEnd ℂ) h
  rw [inner_conj_symm, inner_conj_symm] at hl
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_left, inner_sub_right, inner_sub_right, u.inner_map_map, hl, h,
    sub_self]

theorem fixed_iff_singleton_spectrum (x : 𝒵₁.evolution.stateSpace A) :
    (∀ g : 𝒵₁.Aut, 𝒵₁.action A g x = x) ↔
      operatorSpectrum (𝒵₁.slice 𝒵₁ x x) = {inner ℂ x x} := by
  rw [𝒵₁.spectrum_self_slice]
  constructor
  · intro h
    ext c
    constructor
    · rintro ⟨g,rfl⟩
      exact congrArg (inner ℂ x) (h g)
    · rintro (rfl : c = inner ℂ x x)
      exact ⟨1,rfl⟩
  · intro h g
    apply (coeff_eq_iff ((𝒵₁.intertwinerOfSymmetry g).app A) x).mp
    exact Set.mem_singleton_iff.mp (h ▸ Set.mem_range_self
      (f := fun g : 𝒵₁.Aut => inner ℂ x (𝒵₁.action A g x)) g)

theorem invariantStates_iff_spectrum (sectors : SectorRepresentatives bordisms partitionFunction
    identities.traceFolds) :
    𝒵₁.InvariantStates ↔ ∀ i : sectors.Index, i ≠ sectors.unitIndex spatial →
      ∀ x : 𝒵₁.sectorFiber sectors i, x ≠ 0 →
        operatorSpectrum (𝒵₁.slice 𝒵₁ x.val x.val) ≠ {inner ℂ x.val x.val} := by
  rw [𝒵₁.invariantStates_iff_sectors sectors]
  refine forall_congr' fun i => forall_congr' fun _ => forall_congr' fun x =>
    forall_congr' fun _ => ?_
  rw [ne_eq, ← 𝒵₁.fixed_iff_singleton_spectrum, not_forall]

end Realization
end Wormholes.TracePairingData
