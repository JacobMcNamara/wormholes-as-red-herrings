module
public import Wormholes.NaturalBanach

/-!
# Matrix coefficients on one tensor factor

Fix theories M,N and a uniformly bounded natural family T from M to N.
For x ∈ M(A) and y ∈ N(A), `slice x y` takes the matrix coefficient
of T_{A ⊔ B} on the first factor, giving a new family indexed by B.
In formulas, its matrix coefficient between z and w is
⟨y ⊗ w | T_{A ⊔ B} | x ⊗ z⟩ (`slice_inner`), with the tensor product
maps understood. This defines an operator on the Banach space of
bounded natural families. To prove naturality we take the limit of
C_A(β) as β ↓ 0 using (4.8).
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

theorem natural_inner (T : 𝒵₁.NatSpace 𝒵₂) (f : bordisms.Hom A B) (x : 𝒵₁.evolution.stateSpace A)
    (y : 𝒵₂.evolution.stateSpace B) :
    inner ℂ y (T.val B (𝒵₁.evolution.op f x)) = inner ℂ (𝒵₂.evolution.op (bordisms.dag f) y) (T.val A x) := by
  rw [T.property A B f x, 𝒵₂.evolution.adjoint, ContinuousLinearMap.adjoint_inner_left]

theorem pure_bound (x : 𝒵₁.evolution.stateSpace A) (B : Obj) : ‖𝒵₁.gradedTensor.pure A B x‖ ≤ ‖x‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => (𝒵₁.gradedTensor.pure_norm A B x z).le

def sliceAt (x : 𝒵₁.evolution.stateSpace A) (y : 𝒵₂.evolution.stateSpace A) (T : 𝒵₁.NatSpace 𝒵₂) (B : Obj) :
    𝒵₁.evolution.stateSpace B →L[ℂ] 𝒵₂.evolution.stateSpace B :=
  (𝒵₂.gradedTensor.pure A B y).adjoint.comp ((T.val (disjointUnion.obj A B)).comp (𝒵₁.gradedTensor.pure A B x))

theorem sliceAt_inner (x : 𝒵₁.evolution.stateSpace A) (y : 𝒵₂.evolution.stateSpace A) (T : 𝒵₁.NatSpace 𝒵₂)
    (z : 𝒵₁.evolution.stateSpace B) (w : 𝒵₂.evolution.stateSpace B) :
    inner ℂ w (𝒵₁.sliceAt 𝒵₂ x y T B z) =
    inner ℂ (𝒵₂.gradedTensor.pure _ _ y w) (T.val _ (𝒵₁.gradedTensor.pure _ _ x z)) :=
  ContinuousLinearMap.adjoint_inner_right _ _ _

theorem sliceAt_bound (x : 𝒵₁.evolution.stateSpace A) (y : 𝒵₂.evolution.stateSpace A) (T : 𝒵₁.NatSpace 𝒵₂)
    (B : Obj) :
    ‖𝒵₁.sliceAt 𝒵₂ x y T B‖ ≤ ‖x‖ * ‖y‖ * ‖T‖ := by
  unfold sliceAt
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map]
  calc
    _ ≤ ‖y‖ * (‖T‖ * ‖x‖) := mul_le_mul (𝒵₂.pure_bound y B)
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (𝒵₁.nat_norm_apply_le 𝒵₂ T _) (𝒵₁.pure_bound x B)
          (norm_nonneg _) (norm_nonneg _))) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by ring

theorem sliceAt_natural (x : 𝒵₁.evolution.stateSpace A) (y : 𝒵₂.evolution.stateSpace A) (T : 𝒵₁.NatSpace 𝒵₂)
    (f : bordisms.Hom B C) (z : 𝒵₁.evolution.stateSpace B) :
    𝒵₁.sliceAt 𝒵₂ x y T C (𝒵₁.evolution.op f z) = 𝒵₂.evolution.op f (𝒵₁.sliceAt 𝒵₂ x y T B z) := by
  apply ext_inner_left ℂ
  intro w
  rw [𝒵₁.sliceAt_inner, ← ContinuousLinearMap.adjoint_inner_left (𝒵₂.evolution.op f), ← 𝒵₂.evolution.adjoint,
    𝒵₁.sliceAt_inner]
  have hl := ((𝒵₁.gradedTensor.pure A C).flip (𝒵₁.evolution.op f z)).continuous.continuousAt.tendsto.comp
    (𝒵₁.evolution.nondegenerate A x)
  have hr := ((𝒵₂.gradedTensor.pure A B).flip (𝒵₂.evolution.op (bordisms.dag f)
    w)).continuous.continuousAt.tendsto.comp
    (𝒵₂.evolution.nondegenerate A y)
  apply tendsto_nhds_unique
    (tendsto_const_nhds.inner ((T.val (disjointUnion.obj A C)).continuous.continuousAt.tendsto.comp hl))
  apply (hr.inner tendsto_const_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have he := 𝒵₁.natural_inner 𝒵₂ T (disjointUnion.pair (cylinders.cyl A t) f) (𝒵₁.gradedTensor.pure A B x z)
    (𝒵₂.gradedTensor.pure A C y w)
  rw [disjointUnion.dagger, cylinders.self A t ht, 𝒵₁.gradedTensor.naturality, 𝒵₂.gradedTensor.naturality] at he
  exact he.symm

def sliced (x : 𝒵₁.evolution.stateSpace A) (y : 𝒵₂.evolution.stateSpace A) (T : 𝒵₁.NatSpace 𝒵₂) :
    𝒵₁.NatSpace 𝒵₂ :=
  ⟨⟨𝒵₁.sliceAt 𝒵₂ x y T, memℓp_infty ⟨‖x‖ * ‖y‖ * ‖T‖, by
    rintro _ ⟨B,rfl⟩
    exact 𝒵₁.sliceAt_bound 𝒵₂ x y T B⟩⟩, fun _ _ f z => 𝒵₁.sliceAt_natural 𝒵₂ x y T f z⟩

theorem nat_ext {T L : 𝒵₁.NatSpace 𝒵₂} (h : ∀ B (z : 𝒵₁.evolution.stateSpace B) (w : 𝒵₂.evolution.stateSpace B),
    inner ℂ w (T.val B z) = inner ℂ w (L.val B z)) : T = L := by
  apply Subtype.ext
  apply lp.ext
  funext B
  exact ContinuousLinearMap.ext fun z => ext_inner_left ℂ (h B z)

def sliceLinear (x : 𝒵₁.evolution.stateSpace A) (y : 𝒵₂.evolution.stateSpace A) :
    𝒵₁.NatSpace 𝒵₂ →ₗ[ℂ] 𝒵₁.NatSpace 𝒵₂ where
  toFun := 𝒵₁.sliced 𝒵₂ x y
  map_add' T L := by
    apply 𝒵₁.nat_ext 𝒵₂
    intro B z w
    change inner ℂ w (𝒵₁.sliceAt 𝒵₂ x y (T+L) B z) =
      inner ℂ w (𝒵₁.sliceAt 𝒵₂ x y T B z + 𝒵₁.sliceAt 𝒵₂ x y L B z)
    rw [inner_add_right, 𝒵₁.sliceAt_inner, 𝒵₁.sliceAt_inner, 𝒵₁.sliceAt_inner]
    exact inner_add_right _ _ _
  map_smul' c T := by
    apply 𝒵₁.nat_ext 𝒵₂
    intro B z w
    change inner ℂ w (𝒵₁.sliceAt 𝒵₂ x y (c • T : 𝒵₁.NatSpace 𝒵₂) B z) = inner ℂ w (c • 𝒵₁.sliceAt 𝒵₂ x y T B z)
    rw [inner_smul_right, 𝒵₁.sliceAt_inner, 𝒵₁.sliceAt_inner]
    exact inner_smul_right _ _ _

theorem sliceLinear_bound (x : 𝒵₁.evolution.stateSpace A) (y : 𝒵₂.evolution.stateSpace A) (T : 𝒵₁.NatSpace 𝒵₂) :
    ‖𝒵₁.sliceLinear 𝒵₂ x y T‖ ≤ ‖x‖ * ‖y‖ * ‖T‖ := by
  let _ : Nonempty Obj := ⟨A⟩
  exact lp.norm_le_of_forall_le' (f := (𝒵₁.sliced 𝒵₂ x y T).val) _ (𝒵₁.sliceAt_bound 𝒵₂ x y T)

/-- A bounded operator on the Banach space of bounded natural families. -/
def slice (x : 𝒵₁.evolution.stateSpace A) (y : 𝒵₂.evolution.stateSpace A) : 𝒵₁.NatSpace 𝒵₂ →L[ℂ] 𝒵₁.NatSpace
    𝒵₂ :=
  (𝒵₁.sliceLinear 𝒵₂ x y).mkContinuous (‖x‖ * ‖y‖) (𝒵₁.sliceLinear_bound 𝒵₂ x y)

theorem slice_bound (x : 𝒵₁.evolution.stateSpace A) (y : 𝒵₂.evolution.stateSpace A) : ‖𝒵₁.slice 𝒵₂ x y‖ ≤
    ‖x‖ * ‖y‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (𝒵₁.sliceLinear_bound 𝒵₂ x y)

theorem slice_inner (x : 𝒵₁.evolution.stateSpace A) (y : 𝒵₂.evolution.stateSpace A) (T : 𝒵₁.NatSpace 𝒵₂)
    (z : 𝒵₁.evolution.stateSpace B) (w : 𝒵₂.evolution.stateSpace B) :
    inner ℂ w ((𝒵₁.slice 𝒵₂ x y T).val B z) =
    inner ℂ (𝒵₂.gradedTensor.pure _ _ y w) (T.val _ (𝒵₁.gradedTensor.pure _ _ x z)) :=
  𝒵₁.sliceAt_inner 𝒵₂ x y T z w

end Realization
end Wormholes.TracePairingData
