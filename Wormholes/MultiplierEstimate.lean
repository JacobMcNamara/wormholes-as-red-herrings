module
public import Wormholes.Representation
public import Wormholes.MomentBound

/-!
# An operator norm estimate in the regular representation

Fix A and x ∈ ℋ̃_A. For T in (7.23) and f ∈ 𝒞_BU^HS(A → B) we prove
‖(T_A f)̂ x‖ ≤ ‖T_A‖ ‖f̂ x‖ by log-convexity for T†T. This uses the
operator norm for the same A throughout and applies to every x, even
when the closed span of manifold states is a proper subspace of ℋ̃_A.
-/
@[expose] public noncomputable section
open Filter
open scoped Topology
namespace Wormholes.TracePairingData.EuclideanEvolution
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {partitionFunction : PartitionFunction reflection} {cylinders :
    bordisms.CylinderSemigroup}
  {evolution : EuclideanEvolution spatial partitionFunction cylinders} {A B C E : Obj}
  (traceFolds : bordisms.TraceFolds) (K : ∀ A B, evolution.HomKetData A B)


theorem action_multiplier_le {leftFamily₁ : bordisms.LeftFamily partitionFunction B C}
    (hT : InBicommutant partitionFunction traceFolds leftFamily₁)
    (f : bordisms.HSHom partitionFunction A B) (x : evolution.stateSpace A) :
    ‖(K A C).action (leftFamily₁ A f) x‖ ≤ ‖leftFamily₁ A‖ * ‖(K A B).action f x‖ := by
  let leftFamily₂ : bordisms.LeftFamily partitionFunction B B := fun E => (leftFamily₁ E).adjoint.comp
    (leftFamily₁ E)
  have hU : InBicommutant partitionFunction traceFolds leftFamily₂ := inBicommutant_comp partitionFunction
    traceFolds hT (inBicommutant_adjoint partitionFunction traceFolds hT)
  have hself : (leftFamily₂ A).adjoint = leftFamily₂ A := by
    simp only [leftFamily₂, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  let d : bordisms.HSHom partitionFunction A B → ℝ := fun g => ‖(K A B).action g x‖
  have hb : ∀ g, d g ≤ ‖x‖ * ‖g‖ := by
    intro g
    have h := (K A B).action.le_of_opNorm_le (K A B).action_norm_le_one g
    rw [one_mul] at h
    rw [mul_comm]
    exact ((K A B).action g).le_of_opNorm_le h x
  have hc : ∀ (c : ℂ) g, d (c • g) = ‖c‖ * d g := by
    intros
    simp only [d, map_smul, smul_apply, norm_smul]
  have hm : ∀ g, d (leftFamily₂ A g) ^ 2 ≤ d g * d (leftFamily₂ A (leftFamily₂ A g)) := by
    intro g
    have h := action_square_le traceFolds K hU g x
    rw [hself] at h
    exact h
  have hn : ‖leftFamily₂ A‖ ≤ ‖leftFamily₁ A‖ ^ 2 := by
    simpa only [ContinuousLinearMap.adjoint.norm_map, pow_two] using
      ContinuousLinearMap.opNorm_comp_le (leftFamily₁ A).adjoint (leftFamily₁ A)
  have h := moment_bound_of_opNorm_le d (fun _ => norm_nonneg _) ‖x‖ hb hc
    (leftFamily₂ A) _ (sq_nonneg _) hn hm f
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  calc
    _ ≤ d f * d (leftFamily₂ A f) := action_square_le traceFolds K hT f x
    _ ≤ d f * (‖leftFamily₁ A‖ ^ 2 * d f) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = (‖leftFamily₁ A‖ * d f) ^ 2 := by ring

end Wormholes.TracePairingData.EuclideanEvolution
