module

public import Wormholes.ParityRecovery

/-!
# The adjoint of a monoidal natural transformation

Naturality of the adjoint follows by applying naturality to the dagger
of each bordism. The component at ∅ is the identity on ℂ, hence so is
its adjoint. For disjoint unions it suffices to test the adjoint on
pure tensors, whose span is dense.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData

universe h h'

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}

namespace Realization

variable {identities : AnalyticData kets} (𝒵₁ : Realization.{h} identities partitionFunction)
  (𝒵₂ : Realization.{h'} identities partitionFunction)
  (T : ∀ A, 𝒵₁.evolution.stateSpace A →L[ℂ] 𝒵₂.evolution.stateSpace A)

/-- Naturality for Euclidean evolution operators passes to the adjoint family. -/
theorem monoidal_adjoint_natural
    (hnat : ∀ A B (f : bordisms.Hom A B) x,
      T B (𝒵₁.evolution.op f x) = 𝒵₂.evolution.op f (T A x))
    (A B : Obj) (f : bordisms.Hom A B) (x : 𝒵₂.evolution.stateSpace A) :
    (T B).adjoint (𝒵₂.evolution.op f x) = 𝒵₁.evolution.op f ((T A).adjoint x) := by
  apply ext_inner_left ℂ
  intro y
  calc
    _ = inner ℂ (T B y) (𝒵₂.evolution.op f x) :=
      ContinuousLinearMap.adjoint_inner_right _ _ _
    _ = inner ℂ (𝒵₂.evolution.op (bordisms.dag f) (T B y)) x := by
      rw [𝒵₂.evolution.adjoint, ContinuousLinearMap.adjoint_inner_left]
    _ = inner ℂ (T A (𝒵₁.evolution.op (bordisms.dag f) y)) x := by
      rw [hnat B A (bordisms.dag f) y]
    _ = inner ℂ (𝒵₁.evolution.op (bordisms.dag f) y) ((T A).adjoint x) :=
      (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
    _ = inner ℂ y (𝒵₁.evolution.op f ((T A).adjoint x)) := by
      rw [𝒵₁.evolution.adjoint, ContinuousLinearMap.adjoint_inner_left]

/-- The component at ∅ fixes 1 and hence acts as the identity on ℂ.
Its adjoint therefore fixes 1 as well. -/
theorem monoidal_adjoint_preservesUnit
    (hunit : T spatial.empty 𝒵₁.evolution.one = 𝒵₂.evolution.one) :
    (T spatial.empty).adjoint 𝒵₂.evolution.one = 𝒵₁.evolution.one := by
  apply ext_inner_left ℂ
  intro y
  calc
    _ = inner ℂ (T spatial.empty y) 𝒵₂.evolution.one :=
      ContinuousLinearMap.adjoint_inner_right _ _ _
    _ = inner ℂ ((𝒵₁.evolution.emptyUnitary y) • 𝒵₂.evolution.one) 𝒵₂.evolution.one := by
      nth_rw 1 [← 𝒵₁.evolution.empty_eq_smul_one y]
      rw [map_smul, hunit]
    _ = inner ℂ ((𝒵₁.evolution.emptyUnitary y) • 𝒵₁.evolution.one) 𝒵₁.evolution.one := by
      simp only [inner_smul_left, inner_self_eq_norm_sq_to_K, 𝒵₁.evolution.norm_one, 𝒵₂.evolution.norm_one]
    _ = inner ℂ y 𝒵₁.evolution.one := by rw [𝒵₁.evolution.empty_eq_smul_one]

/-- Product inner products and pure-tensor density pass tensor compatibility
to the adjoint family, without any norm bound or surjectivity assumption. -/
theorem monoidal_adjoint_tensor
    (htens : ∀ A B (x : 𝒵₁.evolution.stateSpace A) (y : 𝒵₁.evolution.stateSpace B),
      T (disjointUnion.obj A B) (𝒵₁.gradedTensor.pure A B x y) = 𝒵₂.gradedTensor.pure A B (T A x) (T B y))
    (A B : Obj) (x : 𝒵₂.evolution.stateSpace A) (y : 𝒵₂.evolution.stateSpace B) :
    (T (disjointUnion.obj A B)).adjoint (𝒵₂.gradedTensor.pure A B x y) =
      𝒵₁.gradedTensor.pure A B ((T A).adjoint x) ((T B).adjoint y) := by
  apply sub_eq_zero.mp
  apply (Submodule.dense_iff_topologicalClosure_eq_top.mpr
    (𝒵₁.gradedTensor.pure_dense A B)).eq_zero_of_inner_right ℂ
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨r, s, rfl⟩ := hz
    rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right, htens,
      𝒵₂.gradedTensor.pure_inner, 𝒵₁.gradedTensor.pure_inner, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_right, sub_self]
  | zero => simp
  | add r s hr hs ihr ihs => simp only [inner_add_left, ihr, ihs, add_zero]
  | smul c r hr ihr => simp only [inner_smul_left, ihr, mul_zero]

end Realization
end Wormholes.TracePairingData
