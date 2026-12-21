module

public import Mathlib
public import EuclideanSemigroup.ApproximateIdentity

/-! Compatibility with the original argument order and nonnegative bound. -/

public section

open Filter Set
open scoped Topology

namespace Wormholes

variable {H Y ι : Type*}
  [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- An eventually uniformly norm-bounded net of continuous linear maps
converges strongly if it converges pointwise on a dense set. The proposed
limit may be any continuous linear map into a different normed space. -/
theorem tendsto_strong_of_dense_bound {l : Filter ι}
    (U : ι → H →L[ℂ] Y) (U₀ : H →L[ℂ] Y)
    {D : Set H} (hD : Dense D)
    (hconv : ∀ x ∈ D, Tendsto (fun i => U i x) l (𝓝 (U₀ x)))
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ᶠ i in l, ‖U i‖ ≤ M) :
    ∀ x : H, Tendsto (fun i => U i x) l (𝓝 (U₀ x)) := by
  let _ := hM -- The library estimate works for any eventual bound.
  exact ContinuousLinearMap.tendsto_apply_of_dense hD hbound hconv

omit [NormedSpace ℂ H] in
/-- The union of ranges of a strongly convergent approximate identity
at positive parameters is dense. Neither linearity nor continuity of the
individual maps is needed for this density assertion. -/
theorem dense_positiveRanges_of_approximateIdentity
    (S : ℝ → H → H)
    (hS : ∀ y : H, Tendsto (fun t => S t y) (𝓝[>] 0) (𝓝 y)) :
    Dense {x : H | ∃ t : ℝ, 0 < t ∧ x ∈ Set.range (S t)} :=
  EuclideanSemigroup.dense_positiveRanges S hS

/-- To check strong convergence of a uniformly bounded operator net, it
suffices to check every vector in the ranges of a strongly convergent
approximate identity at positive parameters. The approximate identity need
not itself have a uniform bound. -/
theorem tendsto_strong_of_approximateIdentity_bound {l : Filter ι}
    (U : ι → H →L[ℂ] Y) (U₀ : H →L[ℂ] Y)
    (S : ℝ → H →L[ℂ] H)
    (hS : ∀ y : H, Tendsto (fun t => S t y) (𝓝[>] 0) (𝓝 y))
    (hconv : ∀ t : ℝ, 0 < t → ∀ y : H,
      Tendsto (fun i => U i (S t y)) l (𝓝 (U₀ (S t y))))
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ᶠ i in l, ‖U i‖ ≤ M) :
    ∀ x : H, Tendsto (fun i => U i x) l (𝓝 (U₀ x)) := by
  let _ := hM -- The library estimate works for any eventual bound.
  exact EuclideanSemigroup.tendsto_apply_of_approximateIdentity U U₀ S hS hconv hbound

end Wormholes
