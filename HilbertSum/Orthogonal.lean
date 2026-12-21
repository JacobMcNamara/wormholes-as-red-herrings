module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily

/-!
# Summability of orthogonal components

Suppose each vector of a pairwise orthogonal family is the component of
one fixed vector along its own span. Bessel's inequality for finite sums
bounds the squared norms. The series then converges in a complete space,
even if the family has zero terms or fails to span the space.
-/

public section

namespace HilbertSum

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The squared norms of the orthogonal components sum to the squared norm
of the limit whenever the vector sum has that limit. -/
theorem hasSum_norm_sq_of_orthogonal (q : ι → H) (z : H)
    (ho : ∀ i j, i ≠ j → inner ℂ (q i) (q j) = 0) (hs : HasSum q z) :
    HasSum (fun i => ‖q i‖ ^ 2) (‖z‖ ^ 2) :=
  TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero (𝕜 := ℂ) (fun i j => ho i j) hs

/-- Orthogonal components detected by a single vector form a summable family. -/
theorem summable_of_orthogonal_components [CompleteSpace H] (q : ι → H) (z : H)
    (ho : ∀ i j, i ≠ j → inner ℂ (q i) (q j) = 0)
    (hz : ∀ i, inner ℂ (q i) z = inner ℂ (q i) (q i)) :
    Summable q := by
  have hp : Pairwise fun i j => inner ℂ (q i) (q j) = 0 := fun i j => ho i j
  have hV := (TauCeti.orthogonalFamily_span_singleton_iff (𝕜 := ℂ) (v := q)).mpr hp
  refine (hV.summable_iff_norm_sq_summable
    (fun i => ⟨q i, Submodule.mem_span_singleton_self _⟩)).mpr ?_
  change Summable fun i => ‖q i‖ ^ 2
  refine summable_of_sum_le (c := ‖z‖ ^ 2) (fun i => sq_nonneg _) fun s => ?_
  have hb := sq_nonneg ‖(∑ i ∈ s, q i) - z‖
  rw [norm_sub_sq (𝕜 := ℂ),
    TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (hp.set_pairwise s),
    sum_inner, map_sum] at hb
  simp only [hz, inner_self_eq_norm_sq] at hb
  linarith

end HilbertSum
