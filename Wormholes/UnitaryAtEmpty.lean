module

public import Wormholes.GradedFactorization

/-!
# Fixing 1 ∈ ℂ at the empty manifold, (4.9)

A family of unitaries intertwining every N̂ can be multiplied
by a common phase so that its component at ∅ sends 1 to 1.
Naturality for cylinders with a twist then implies compatibility
with fermion parity when the twist acts by parity. Here we use
non-degeneracy (4.8) for the cylinders without the twist.
-/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace Wormholes.TracePairingData.EuclideanEvolution

universe h k

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {partitionFunction : PartitionFunction reflection} {cylinders :
    bordisms.CylinderSemigroup}
  (evolution₁ : EuclideanEvolution.{h} spatial partitionFunction cylinders) (evolution₂ :
    EuclideanEvolution.{k} spatial partitionFunction cylinders)

/-- Choose the common phase so that the unitary at ∅ preserves 1.
The family still intertwines every bordism operator. -/
theorem normalize_natural
    (u : ∀ A, evolution₁.stateSpace A ≃ₗᵢ[ℂ] evolution₂.stateSpace A)
    (hu : ∀ A B (f : bordisms.Hom A B) (x : evolution₁.stateSpace A), u B (evolution₁.op f x) =
      evolution₂.op f (u A x)) :
    ∃ v : ∀ A, evolution₁.stateSpace A ≃ₗᵢ[ℂ] evolution₂.stateSpace A,
      v spatial.empty evolution₁.one = evolution₂.one ∧
      ∀ A B (f : bordisms.Hom A B) (x : evolution₁.stateSpace A), v B (evolution₁.op f x) =
        evolution₂.op f (v A x) := by
  let z : ℂ := evolution₂.emptyUnitary (u spatial.empty evolution₁.one)
  have hz : ‖z‖ = 1 := by
    simp only [z, LinearIsometryEquiv.norm_map, evolution₁.norm_one]
  have hz0 : z ≠ 0 := by
    intro hzero
    simp only [hzero, norm_zero] at hz
    exact zero_ne_one hz
  let c : ℂ := z⁻¹
  have hc : ‖c‖ = 1 := by simp only [c, norm_inv, hz, inv_one]
  have hc0 : c ≠ 0 := inv_ne_zero hz0
  let v (A : Obj) : evolution₁.stateSpace A ≃ₗᵢ[ℂ] evolution₂.stateSpace A :=
    { toLinearEquiv := (u A).toLinearEquiv.trans (LinearEquiv.smulOfNeZero ℂ (evolution₂.stateSpace A) c hc0)
      norm_map' := fun x => by
        change ‖c • u A x‖ = ‖x‖
        rw [norm_smul, hc, one_mul, (u A).norm_map] }
  refine ⟨v, ?_, ?_⟩
  · apply evolution₂.emptyUnitary.injective
    change evolution₂.emptyUnitary (c • u spatial.empty evolution₁.one) = evolution₂.emptyUnitary evolution₂.one
    rw [map_smul]
    change z⁻¹ * z = evolution₂.emptyUnitary (evolution₂.emptyUnitary.symm 1)
    rw [inv_mul_cancel₀ hz0, LinearIsometryEquiv.apply_symm_apply]
  · intro A B f x
    change c • u B (evolution₁.op f x) = evolution₂.op f (c • u A x)
    rw [hu, map_smul]

/-- Naturality for geometric twisted collars determines parity compatibility
by the strong limit of their ordinary cylinder factors. -/
theorem natural_intertwines_parity {disjointUnion : bordisms.TensorData}
    (V : GradedFactorization evolution₁ disjointUnion) (W : GradedFactorization evolution₂ disjointUnion)
    (twist : ∀ A, ℝ → bordisms.Hom A A)
    (hF : ∀ A t, 0 < t → ∀ x : evolution₁.stateSpace A,
      evolution₁.op (twist A t) x = evolution₁.op (cylinders.cyl A t) ((V.grade A).parity x))
    (hG : ∀ A t, 0 < t → ∀ x : evolution₂.stateSpace A,
      evolution₂.op (twist A t) x = evolution₂.op (cylinders.cyl A t) ((W.grade A).parity x))
    (u : ∀ A, evolution₁.stateSpace A ≃ₗᵢ[ℂ] evolution₂.stateSpace A)
    (hu : ∀ A B (f : bordisms.Hom A B) (x : evolution₁.stateSpace A), u B (evolution₁.op f x) =
      evolution₂.op f (u A x))
    (A : Obj) (x : evolution₁.stateSpace A) :
    u A ((V.grade A).parity x) = (W.grade A).parity (u A x) := by
  have hleft : Tendsto
      (fun t => u A (evolution₁.op (cylinders.cyl A t) ((V.grade A).parity x)))
      (𝓝[>] (0 : ℝ)) (𝓝 (u A ((V.grade A).parity x))) :=
    ((u A).continuous.tendsto _).comp (evolution₁.nondegenerate A ((V.grade A).parity x))
  have heq : (fun t => u A (evolution₁.op (cylinders.cyl A t) ((V.grade A).parity x))) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun t => evolution₂.op (cylinders.cyl A t) ((W.grade A).parity (u A x))) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [← hF A t ht x, hu A A (twist A t) x, hG A t ht (u A x)]
  exact tendsto_nhds_unique (hleft.congr' heq)
    (evolution₂.nondegenerate A ((W.grade A).parity (u A x)))

end Wormholes.TracePairingData.EuclideanEvolution
