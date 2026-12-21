module
public import Wormholes.PreparedProjector
public import Wormholes.SliceSpectrum

/-!
# Matrix coefficients of bounded natural transformations

Let T be a bounded natural transformation and x,y vectors at A.
Evaluating `slice x y T` at ∅ between 1 and 1 gives ⟨y, T_A x⟩.
For a natural endomorphism, T_∅ is a scalar. Naturality at each
bordism M : ∅ ⟶ B shows that T_B acts by this scalar on M̂(1).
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
local instance detectSpaceGroup : NormedAddCommGroup (𝒵₁.NatSpace 𝒵₂) := by infer_instance
local instance detectSpaceNormed : NormedSpace ℂ (𝒵₁.NatSpace 𝒵₂) := by infer_instance

def scaleEnd (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (c : ℂ) : E →L[ℂ] E :=
    c • ContinuousLinearMap.id ℂ E


local instance detectModule : Module ℂ (𝒵₁.NatSpace 𝒵₂) :=
  Submodule.module (𝒵₁.naturalSubmodule 𝒵₂)

local instance detectMulAction : MulAction ℂ (𝒵₁.NatSpace 𝒵₂) :=
  (Submodule.module (𝒵₁.naturalSubmodule 𝒵₂)).toDistribMulAction.toMulAction

theorem unR_dagger (A : Obj) (t : ℝ) (ht : 0 < t) (x : 𝒵₁.evolution.stateSpace A) :
    𝒵₁.evolution.op (bordisms.dag (identities.collars.reversals.unR A t))
      (𝒵₁.gradedTensor.pure _ _ x 𝒵₁.evolution.one) =
      𝒵₁.evolution.op (cylinders.cyl A t) x := by
  apply ext_inner_right ℂ
  intro y
  rw [𝒵₁.evolution.adjoint, ContinuousLinearMap.adjoint_inner_left, 𝒵₁.unit.right A t ht,
    𝒵₁.gradedTensor.pure_inner, inner_self_eq_norm_sq_to_K, 𝒵₁.evolution.norm_one]
  rw [← (𝒵₁.evolution.op (cylinders.cyl A t)).adjoint_inner_left, ← 𝒵₁.evolution.adjoint, cylinders.self A t ht]
  simp

def coefficientAtEmpty (T : 𝒵₁.NatSpace 𝒵₂) : ℂ := inner ℂ 𝒵₂.evolution.one (T.val spatial.empty
    𝒵₁.evolution.one)

theorem coefficientAtEmpty_slice (x : 𝒵₁.evolution.stateSpace A) (y : 𝒵₂.evolution.stateSpace A)
    (T : 𝒵₁.NatSpace 𝒵₂) :
    𝒵₁.coefficientAtEmpty 𝒵₂ (𝒵₁.slice 𝒵₂ x y T) = inner ℂ y (T.val A x) := by
  rw [coefficientAtEmpty, 𝒵₁.slice_inner]
  have hl := ((𝒵₁.gradedTensor.pure A spatial.empty).flip 𝒵₁.evolution.one).continuous.continuousAt.tendsto.comp
    (𝒵₁.evolution.nondegenerate A x)
  apply tendsto_nhds_unique (tendsto_const_nhds.inner
    ((T.val (disjointUnion.obj A spatial.empty)).continuous.continuousAt.tendsto.comp hl))
  apply ((𝒵₂.evolution.nondegenerate A y).inner tendsto_const_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have he := 𝒵₁.natural_inner 𝒵₂ T (identities.collars.reversals.unR A t) x (𝒵₂.gradedTensor.pure A
    spatial.empty y 𝒵₂.evolution.one)
  rw [𝒵₁.unit.right A t ht, 𝒵₂.unR_dagger A t ht] at he
  exact he.symm

abbrev EndNat := 𝒵₁.NatSpace 𝒵₂ →L[ℂ] 𝒵₁.NatSpace 𝒵₂

/-- Evaluate the image of the projector onto the prepared states at ∅. -/
def momentAtUnit (L : 𝒵₁.EndNat 𝒵₁) : ℂ :=
  𝒵₁.coefficientAtEmpty 𝒵₁ (L 𝒵₁.preparedProjector)

theorem momentAtUnit_slice (x y : 𝒵₁.evolution.stateSpace A) :
    𝒵₁.momentAtUnit (𝒵₁.slice 𝒵₁ x y) = inner ℂ y (𝒵₁.preparedProjector.val A x) :=
  𝒵₁.coefficientAtEmpty_slice 𝒵₁ x y 𝒵₁.preparedProjector

theorem momentAtUnit_nonunit (sectors : SectorRepresentatives bordisms partitionFunction identities.traceFolds)
    (i : sectors.Index) (hi : i ≠ sectors.unitIndex spatial) (x : 𝒵₁.sectorFiber sectors i) :
    𝒵₁.momentAtUnit (𝒵₁.slice 𝒵₁ x.val x.val) = 0 := by
  rw [𝒵₁.momentAtUnit_slice]
  exact inner_eq_zero_symm.mpr
    (𝒵₁.nonunit_sector_orthogonal_preparedSubspace sectors i hi x _ (𝒵₁.preparedProjector_mem _ x.val))

theorem nat_empty (T : 𝒵₁.NatSpace 𝒵₁) :
    T.val spatial.empty 𝒵₁.evolution.one = 𝒵₁.coefficientAtEmpty 𝒵₁ T • 𝒵₁.evolution.one := by
  have he := 𝒵₁.evolution.empty_eq_smul_one (T.val spatial.empty 𝒵₁.evolution.one)
  unfold coefficientAtEmpty
  nth_rw 2 [← he]
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K, 𝒵₁.evolution.norm_one]
  simpa using he.symm

/-- All natural endomorphisms act on preparations by the scalar at ∅. -/
theorem nat_prepared (T : 𝒵₁.NatSpace 𝒵₁) (x : 𝒵₁.evolution.stateSpace A)
    (hx : x ∈ preparedSubspace (𝒵₁.evolution.prepare A)) :
    T.val A x = 𝒵₁.coefficientAtEmpty 𝒵₁ T • x := by
  let L := T.val A - 𝒵₁.coefficientAtEmpty 𝒵₁ T • ContinuousLinearMap.id ℂ (𝒵₁.evolution.stateSpace A)
  have hl : preparedSubspace (𝒵₁.evolution.prepare A) ≤ L.ker := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨a, rfl⟩
      change T.val A (𝒵₁.evolution.prepare A a) - 𝒵₁.coefficientAtEmpty 𝒵₁ T • 𝒵₁.evolution.prepare A a = 0
      unfold EuclideanEvolution.prepare
      rw [T.property, 𝒵₁.nat_empty, map_smul, sub_self]
    · exact L.isClosed_ker
  exact sub_eq_zero.mp (show T.val A x - 𝒵₁.coefficientAtEmpty 𝒵₁ T • x = 0 from hl hx)

/-- Once a vector is prepared, its diagonal slice is scalar. -/
theorem scalar_slice_of_prepared (x : 𝒵₁.evolution.stateSpace A) (hx : x ∈ preparedSubspace
    (𝒵₁.evolution.prepare A)) :
    𝒵₁.slice 𝒵₁ x x = scaleEnd (𝒵₁.NatSpace 𝒵₁) (inner ℂ x x) := by
  apply ContinuousLinearMap.ext
  intro T
  apply 𝒵₁.nat_ext 𝒵₁
  intro B z w
  change inner ℂ w ((𝒵₁.slice 𝒵₁ x x T).val B z) = inner ℂ w ((inner ℂ x x) • T.val B z)
  have e : 𝒵₁.slice 𝒵₁ z w (𝒵₁.slice 𝒵₁ x x T) = 𝒵₁.slice 𝒵₁ x x (𝒵₁.slice 𝒵₁ z w T) :=
    DFunLike.congr_fun (𝒵₁.slice_commute 𝒵₁ z w x x).eq T
  rw [← 𝒵₁.coefficientAtEmpty_slice, e, 𝒵₁.coefficientAtEmpty_slice, 𝒵₁.nat_prepared _ x hx, inner_smul_right,
    𝒵₁.coefficientAtEmpty_slice, inner_smul_right, mul_comm]

theorem prepared_iff_scalar_slice (x : 𝒵₁.evolution.stateSpace A) :
    x ∈ preparedSubspace (𝒵₁.evolution.prepare A) ↔
      𝒵₁.slice 𝒵₁ x x = scaleEnd (𝒵₁.NatSpace 𝒵₁) (inner ℂ x x) := by
  refine ⟨𝒵₁.scalar_slice_of_prepared x, fun h => ?_⟩
  have he : inner ℂ x (𝒵₁.preparedProjector.val A x) = inner ℂ x x := by
    rw [← 𝒵₁.momentAtUnit_slice, h]
    change inner ℂ 𝒵₁.evolution.one ((inner ℂ x x) • 𝒵₁.preparedProjector.val spatial.empty 𝒵₁.evolution.one) = _
    rw [𝒵₁.preparedProjector_one, inner_smul_right]
    have h1 : inner ℂ 𝒵₁.evolution.one 𝒵₁.evolution.one = 1 := by
      rw [inner_self_eq_norm_sq_to_K, 𝒵₁.evolution.norm_one]
      simp
    rw [h1, mul_one]
  have hz : x - 𝒵₁.preparedProjector.val A x = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [inner_sub_left, inner_sub_right, he, ← ContinuousLinearMap.adjoint_inner_right
      (𝒵₁.preparedProjector.val A), 𝒵₁.preparedProjector_adjoint, map_sub, 𝒵₁.preparedProjector_idem,
      sub_self, sub_self, inner_zero_right, sub_self]
  rw [sub_eq_zero.mp hz]
  exact 𝒵₁.preparedProjector_mem A x

/-- The remaining equality is exactly the exclusion of a non-scalar
diagonal slice whose spectrum consists only of the value at the identity. -/
theorem invariantStates_iff_scalar_of_spectrum :
    𝒵₁.InvariantStates ↔ ∀ (A : Obj) (x : 𝒵₁.evolution.stateSpace A),
      operatorSpectrum (𝒵₁.slice 𝒵₁ x x) = {inner ℂ x x} →
      𝒵₁.slice 𝒵₁ x x = scaleEnd (𝒵₁.NatSpace 𝒵₁) (inner ℂ x x) := by
  simp only [← 𝒵₁.fixed_iff_singleton_spectrum, ← 𝒵₁.prepared_iff_scalar_slice]
  constructor
  · rintro ⟨_, _, _, h⟩ A x hx
    rw [h A, mem_fixedSubspace_iff]
    exact hx
  · intro h
    exact ⟨𝒵₁.compact_aut, 𝒵₁.hausdorff_aut, 𝒵₁.topological_group_aut, fun A =>
      le_antisymm (𝒵₁.prepared_le_fixed A) (fun x hx => h A x ((mem_fixedSubspace_iff _ _).mp hx))⟩

end Realization
end Wormholes.TracePairingData
