module
public import Wormholes.SliceCharacter
public import Wormholes.ContractivePairing
public import Wormholes.MonoidalContraction

/-!
# A unitary monoidal natural isomorphism for Theorem 1.1(b)

Let 𝒵₁ and 𝒵₂ have the same partition function. We use
the commuting operators `slice x y` on bounded natural families from
𝒵₁ to 𝒵₂. A character χ gives the matrix coefficients of g_A by
⟨y | g_A x⟩ = χ(`slice x y`). Multiplicativity gives compatibility
with the tensor product. The identities for the cylinder states imply
that the contractions g_A are unitary.

This proves existence of the comparison in §9.3.2 directly on the
theories, without a uniqueness theorem for fiber functors as input.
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

local instance recoveryModule : Module ℂ (𝒵₁.NatSpace 𝒵₂) :=
  Submodule.module (𝒵₁.naturalSubmodule 𝒵₂)

local instance recoveryMulAction : MulAction ℂ (𝒵₁.NatSpace 𝒵₂) :=
  (Submodule.module (𝒵₁.naturalSubmodule 𝒵₂)).toDistribMulAction.toMulAction

variable {χ : 𝒵₁.SliceFunctional 𝒵₂}

theorem exists_sliceMap (hχ : 𝒵₁.SliceCharacter 𝒵₂ χ) (A : Obj) :
    ∃ T : 𝒵₁.evolution.stateSpace A →L[ℂ] 𝒵₂.evolution.stateSpace A, ‖T‖ ≤ 1 ∧
      ∀ x y, inner ℂ y (T x) = χ (𝒵₁.slice 𝒵₂ x y) := by
  apply exists_map_of_contractive_pairing (fun x y => χ (𝒵₁.slice 𝒵₂ x y))
  · intro x x' y
    rw [𝒵₁.slice_add_left, map_add]
  · intro c x y
    rw [𝒵₁.slice_smul_left, map_smul, smul_eq_mul]
  · intro x y y'
    rw [𝒵₁.slice_add_right, map_add]
  · intro c x y
    rw [𝒵₁.slice_smul_right, map_smul, smul_eq_mul]
  · exact fun x y => (hχ.bound _).trans (𝒵₁.slice_bound 𝒵₂ x y)

/-- Every joint character is given on slices by a unitary monoidal
natural comparison. -/
theorem iso_of_sliceCharacter (hχ : 𝒵₁.SliceCharacter 𝒵₂ χ) :
    ∃ e : 𝒵₁.toQFTWithCylinderIdentities.Iso 𝒵₂.toQFTWithCylinderIdentities,
      ∀ (A : Obj) (x : 𝒵₁.evolution.stateSpace A) (y : 𝒵₂.evolution.stateSpace A), inner ℂ y (e.app A x) =
        χ (𝒵₁.slice 𝒵₂ x y) := by
  choose T hb hc using 𝒵₁.exists_sliceMap 𝒵₂ hχ
  have hu : T spatial.empty 𝒵₁.evolution.one = 𝒵₂.evolution.one := by
    apply ext_inner_left ℂ
    intro y
    rw [← 𝒵₂.evolution.empty_eq_smul_one y, inner_smul_left, inner_smul_left, hc,
      𝒵₁.slice_unit, hχ.unit, inner_self_eq_norm_sq_to_K, 𝒵₂.evolution.norm_one]
    simp
  have hn (A B : Obj) (f : bordisms.Hom A B) (x : 𝒵₁.evolution.stateSpace A) :
      T B (𝒵₁.evolution.op f x) = 𝒵₂.evolution.op f (T A x) := by
    apply ext_inner_left ℂ
    intro y
    rw [hc, 𝒵₁.slice_natural, ← hc, 𝒵₂.evolution.adjoint, ContinuousLinearMap.adjoint_inner_left]
  have ht (A B : Obj) (x : 𝒵₁.evolution.stateSpace A) (z : 𝒵₁.evolution.stateSpace B) :
      T (disjointUnion.obj A B) (𝒵₁.gradedTensor.pure A B x z) = 𝒵₂.gradedTensor.pure A B (T A x) (T B z) := by
    apply (innerSL_inj (𝕜 := ℂ)).mp
    apply 𝒵₂.gradedTensor.toFactorization.ext_on_pure
    intro y w
    rw [innerSL_apply_apply, innerSL_apply_apply]
    apply (starRingEnd ℂ).injective
    rw [inner_conj_symm, inner_conj_symm, hc, 𝒵₁.slice_tensor, hχ.mul, 𝒵₂.gradedTensor.pure_inner,
      hc, hc, mul_comm]
  obtain ⟨e, he⟩ := 𝒵₁.exists_iso_of_monoidal_contraction 𝒵₂ T hb hu hn ht
  exact ⟨e, fun A x y => by rw [he, hc]⟩

/-- The full unitary, parity-preserving, tensor-compatible comparison.
The two state-space universes are independent. -/
theorem monoidal_uniqueness : Nonempty (𝒵₁.toQFTWithCylinderIdentities.Iso 𝒵₂.toQFTWithCylinderIdentities) := by
  obtain ⟨_, hχ⟩ := 𝒵₁.exists_sliceCharacter 𝒵₂
  obtain ⟨e, _⟩ := 𝒵₁.iso_of_sliceCharacter 𝒵₂ hχ
  exact ⟨e⟩

end Realization

/-- Apply monoidal uniqueness to any two theories with the given ζ. -/
theorem AnalyticData.uniqueness (identities : AnalyticData kets) (partitionFunction :
    PartitionFunction reflection) :
    AnalyticData.Uniqueness.{h,h'} identities partitionFunction :=
  fun M N => M.monoidal_uniqueness N

end Wormholes.TracePairingData
