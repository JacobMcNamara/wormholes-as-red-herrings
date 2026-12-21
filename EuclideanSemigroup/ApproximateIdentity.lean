module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.Normed.Operator.Dense

/-!
# Testing strong convergence on the ranges of an approximate identity

For the density argument, only pointwise convergence to the identity in
a topological space is needed. The operator estimate comes from Tau Ceti.
-/

public section

open Filter Set
open scoped Topology

namespace EuclideanSemigroup

/-- The union of positive-length ranges of any strongly convergent
approximate identity is dense. Neither linearity nor continuity of the
individual maps is needed for this density assertion. -/
theorem dense_positiveRanges {H : Type*} [TopologicalSpace H]
    (S : ℝ → H → H)
    (hS : ∀ y : H, Tendsto (fun t => S t y) (𝓝[>] 0) (𝓝 y)) :
    Dense {x : H | ∃ t : ℝ, 0 < t ∧ x ∈ Set.range (S t)} := by
  intro x
  apply mem_closure_of_tendsto (hS x)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [hpos] with t ht
  exact ⟨t, ht, x, rfl⟩

variable {H Y ι : Type*}
  [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- To check strong convergence of a uniformly bounded operator net, it
suffices to check every vector in the positive-length ranges of a strongly
convergent approximate identity. The approximate identity need not itself
have a uniform bound. -/
theorem tendsto_apply_of_approximateIdentity {l : Filter ι}
    (U : ι → H →L[ℂ] Y) (U₀ : H →L[ℂ] Y)
    (S : ℝ → H →L[ℂ] H)
    (hS : ∀ y : H, Tendsto (fun t => S t y) (𝓝[>] 0) (𝓝 y))
    (hconv : ∀ t : ℝ, 0 < t → ∀ y : H,
      Tendsto (fun i => U i (S t y)) l (𝓝 (U₀ (S t y))))
    {M : ℝ} (hbound : ∀ᶠ i in l, ‖U i‖ ≤ M) :
    ∀ x : H, Tendsto (fun i => U i x) l (𝓝 (U₀ x)) := by
  refine ContinuousLinearMap.tendsto_apply_of_dense
    (dense_positiveRanges (fun t => S t) hS) hbound (g := U₀) ?_
  intro x hx
  obtain ⟨t, ht, y, rfl⟩ := hx
  exact hconv t ht y

end EuclideanSemigroup
