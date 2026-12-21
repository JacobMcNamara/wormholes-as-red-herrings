module

public import Wormholes.PinPlusDoubleCover
public import Mathlib.Topology.Algebra.Monoid

/-!
# Compactness of the Pin⁺ group

Lift a factorization of any orthogonal transformation into at most
`finrank ℝ V` reflections. The identity pads the shorter factorizations
and covers a zero normal. The two lifts then lie in a compact set of
products and its translate by the central deck transformation.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus

open Submodule
open scoped Pointwise

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private def generators (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    Set (pinPlus V) :=
  insert 1 (Set.range (fun n : {v : V // ‖v‖ = 1} => reflectionLift n.val n.property))

variable [FiniteDimensional ℝ V]

private theorem lift_normal (v : V) :
    ∃ x ∈ generators V, pinProjection V x = (ℝ ∙ v)ᗮ.reflection := by
  by_cases hv : v = 0
  · subst v
    refine ⟨1, Set.mem_insert _ _, ?_⟩
    rw [map_one]
    apply LinearIsometryEquiv.ext
    intro x
    exact (reflection_mem_subspace_eq_self (K := (ℝ ∙ (0 : V))ᗮ) (x := x) (by simp)).symm
  · have hnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have hu : ‖‖v‖⁻¹ • v‖ = 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hnorm]
    refine ⟨reflectionLift _ hu, Set.mem_insert_of_mem _ ⟨⟨_, hu⟩, rfl⟩, ?_⟩
    exact (pinProjection_reflection _ hu).trans (congrArg (fun K : Submodule ℝ V => Kᗮ.reflection)
      (span_singleton_smul_eq (inv_ne_zero hnorm).isUnit v))

private theorem lift_product (l : List V) :
    ∃ x ∈ generators V ^ l.length,
      pinProjection V x = (l.map fun v => (ℝ ∙ v)ᗮ.reflection).prod := by
  induction l with
  | nil => exact ⟨1, Set.one_mem_pow (Set.mem_insert _ _), map_one _⟩
  | cons v l ih =>
    obtain ⟨x, hx, ex⟩ := lift_normal v
    obtain ⟨y, hy, ey⟩ := ih
    refine ⟨x * y, ?_, ?_⟩
    · rw [List.length_cons, pow_succ']
      exact Set.mul_mem_mul hx hy
    · rw [map_mul, ex, ey, List.map_cons, List.prod_cons]

private theorem bounded_lift (f : V ≃ₗᵢ[ℝ] V) :
    ∃ x ∈ generators V ^ Module.finrank ℝ V, pinProjection V x = f := by
  obtain ⟨l, hl, rfl⟩ := f.reflections_generate_dim
  obtain ⟨x, hx, h⟩ := lift_product l
  exact ⟨x, Set.pow_subset_pow_right (Set.mem_insert _ _) hl hx, h⟩

variable [TopologicalSpace (pinPlus V)] [ContinuousMul (pinPlus V)]

private theorem compact_products
    (h : Continuous (fun n : {v : V // ‖v‖ = 1} => reflectionLift n.val n.property)) (k : ℕ) :
    IsCompact (generators V ^ k) := by
  have hs : IsCompact {v : V | ‖v‖ = 1} := by
    simpa only [Metric.sphere, dist_zero_right] using isCompact_sphere (0 : V) 1
  have : CompactSpace {v : V // ‖v‖ = 1} := isCompact_iff_compactSpace.mp hs
  have hgen : IsCompact (generators V) := (isCompact_range h).insert 1
  induction k with
  | zero => rw [pow_zero]; exact isCompact_singleton
  | succ k ih => rw [pow_succ]; exact ih.mul hgen

theorem pinPlus_compact [Nontrivial V]
    (h : Continuous (fun n : {v : V // ‖v‖ = 1} => reflectionLift n.val n.property)) :
    CompactSpace (pinPlus V) := by
  let K := generators V ^ Module.finrank ℝ V
  have hK : IsCompact K := compact_products h _
  have hcover : K ∪ (fun x => pinDeck V * x) '' K = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨y, hy, he⟩ := bounded_lift (pinProjection V x)
    rcases (pinProjection_fiber x y).mp he.symm with hx | hx
    · exact Or.inl ((Subtype.ext hx : x = y).symm ▸ hy)
    · exact Or.inr ⟨y, hy, Subtype.ext ((pinDeck_mul y).trans hx.symm)⟩
  constructor
  rw [← hcover]
  exact hK.union (hK.image (continuous_const.mul continuous_id))

end Wormholes.PinPlus
