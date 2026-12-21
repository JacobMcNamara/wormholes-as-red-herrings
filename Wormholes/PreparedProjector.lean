module

public import Wormholes.NaturalBanach

/-!
# The bounded natural projector onto prepared states

The closed prepared subspaces are preserved by every evolution map and its
adjoint. Their orthogonal projections therefore form a uniformly bounded
natural transformation, with norm at most one.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData

universe h
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}

namespace Realization

variable {identities : AnalyticData kets} (𝒵 : Realization.{h} identities partitionFunction)

instance prepared_hasOrthogonalProjection (A : Obj) :
    (preparedSubspace (𝒵.evolution.prepare A)).HasOrthogonalProjection := by
  have : CompleteSpace (preparedSubspace (𝒵.evolution.prepare A)) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  infer_instance

/-- The orthogonal projector onto prepared states is a bounded natural
transformation on the full realization. -/
def preparedProjector : 𝒵.NatSpace 𝒵 := by
  refine ⟨⟨fun A => (preparedSubspace (𝒵.evolution.prepare A)).starProjection, ?_⟩, ?_⟩
  · apply memℓp_infty
    refine ⟨1, ?_⟩
    rintro _ ⟨A, rfl⟩
    exact (preparedSubspace (𝒵.evolution.prepare A)).starProjection_norm_le
  · intro A B f x
    change (preparedSubspace (𝒵.evolution.prepare B)).starProjection (𝒵.evolution.op f x) =
      𝒵.evolution.op f ((preparedSubspace (𝒵.evolution.prepare A)).starProjection x)
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact 𝒵.evolution.op_mem_prepared f _ (Submodule.starProjection_apply_mem _ x)
    · intro y hy
      rw [← map_sub, ← (𝒵.evolution.op f).adjoint_inner_right, ← 𝒵.evolution.adjoint]
      exact Submodule.starProjection_inner_eq_zero x _
        (𝒵.evolution.op_mem_prepared (bordisms.dag f) y hy)

/-- The coordinate operator is the ordinary Hilbert-space orthogonal projection. -/
theorem preparedProjector_apply (A : Obj) (x : 𝒵.evolution.stateSpace A) :
    𝒵.preparedProjector.val A x = (preparedSubspace (𝒵.evolution.prepare A)).starProjection x := rfl

theorem preparedProjector_fixed (A : Obj) (x : 𝒵.evolution.stateSpace A)
    (hx : x ∈ preparedSubspace (𝒵.evolution.prepare A)) : 𝒵.preparedProjector.val A x = x :=
  Submodule.starProjection_eq_self_iff.mpr hx

theorem preparedProjector_mem (A : Obj) (x : 𝒵.evolution.stateSpace A) :
    𝒵.preparedProjector.val A x ∈ preparedSubspace (𝒵.evolution.prepare A) :=
  Submodule.starProjection_apply_mem _ x

-- This is the inherited subtype norm, stated explicitly to avoid the
-- source-equals-target typeclass search in the following norm estimate.
local instance preparedNatNorm : Norm (𝒵.NatSpace 𝒵) := ⟨fun T => ‖T.val‖⟩

theorem preparedProjector_norm_le_one : ‖𝒵.preparedProjector‖ ≤ 1 :=
  lp.norm_le_of_forall_le zero_le_one
    (fun A => (preparedSubspace (𝒵.evolution.prepare A)).starProjection_norm_le)

theorem preparedProjector_idem (A : Obj) (x : 𝒵.evolution.stateSpace A) :
    𝒵.preparedProjector.val A (𝒵.preparedProjector.val A x) = 𝒵.preparedProjector.val A x :=
  𝒵.preparedProjector_fixed A _ (𝒵.preparedProjector_mem A x)

theorem preparedProjector_adjoint (A : Obj) :
    (𝒵.preparedProjector.val A).adjoint = 𝒵.preparedProjector.val A :=
  (isSelfAdjoint_starProjection (preparedSubspace (𝒵.evolution.prepare A))).adjoint_eq

/-- By (4.8), prepared states converge to 1 ∈ ℋ̃_∅. -/
theorem one_mem_prepared : 𝒵.evolution.one ∈ preparedSubspace (𝒵.evolution.prepare spatial.empty) := by
  have hc : IsClosed (preparedSubspace (𝒵.evolution.prepare spatial.empty) : Set (𝒵.evolution.stateSpace
    spatial.empty)) :=
    Submodule.isClosed_topologicalClosure _
  apply hc.mem_of_tendsto (𝒵.evolution.nondegenerate spatial.empty 𝒵.evolution.one)
  apply Filter.Eventually.of_forall
  intro t
  have h := (𝒵.evolution.preparedKet spatial.empty (spatial.prepare spatial.empty (cylinders.cyl spatial.empty
    t))).property
  change 𝒵.evolution.prepare spatial.empty (spatial.prepare spatial.empty (cylinders.cyl spatial.empty t)) ∈
    preparedSubspace (𝒵.evolution.prepare spatial.empty) at h
  simpa only [SetLike.mem_coe, EuclideanEvolution.prepare, Equiv.symm_apply_apply] using h

@[simp]
theorem preparedProjector_one : 𝒵.preparedProjector.val spatial.empty 𝒵.evolution.one = 𝒵.evolution.one :=
  𝒵.preparedProjector_fixed spatial.empty 𝒵.evolution.one 𝒵.one_mem_prepared

theorem preparedProjector_eq_zero_of_orthogonal (A : Obj) (x : 𝒵.evolution.stateSpace A)
    (hx : x ∈ (preparedSubspace (𝒵.evolution.prepare A))ᗮ) : 𝒵.preparedProjector.val A x = 0 :=
  (Submodule.starProjection_apply_eq_zero_iff _).mpr hx

/-- The projector vanishes precisely on vectors orthogonal to every named
preparation, equivalently to their closed span. -/
theorem preparedProjector_eq_zero_iff (A : Obj) (x : 𝒵.evolution.stateSpace A) :
    𝒵.preparedProjector.val A x = 0 ↔
      ∀ a : reflection.Filling A, inner ℂ (𝒵.evolution.prepare A a) x = 0 := by
  constructor
  · intro hx a
    have horth : x ∈ (preparedSubspace (𝒵.evolution.prepare A))ᗮ :=
      (Submodule.starProjection_apply_eq_zero_iff _).mp hx
    exact horth _ (𝒵.evolution.preparedKet A a).property
  · intro hx
    apply 𝒵.preparedProjector_eq_zero_of_orthogonal A x
    apply (Submodule.mem_orthogonal' _ _).mpr
    have hle : preparedSubspace (𝒵.evolution.prepare A) ≤ (innerSL ℂ x).ker := by
      apply Submodule.topologicalClosure_minimal
      · apply Submodule.span_le.mpr
        rintro _ ⟨a, rfl⟩
        exact inner_eq_zero_symm.mpr (hx a)
      · exact ContinuousLinearMap.isClosed_ker _
    exact fun y hy => hle hy

end Realization
end Wormholes.TracePairingData
