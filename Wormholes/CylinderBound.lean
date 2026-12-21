module

public import Mathlib
public import EuclideanSemigroup.Bound

/-! Compatibility for the positive-time norm and convergence estimates. -/

public section

open Filter Set
open scoped Topology

namespace Wormholes

export EuclideanSemigroup (cylinder_norm_bound_of_bounded_away cylinder_strong_tendsto_of_dense
  cylinder_strong_tendsto_of_dense_of_norm_continuous)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

omit [CompleteSpace H] in
/-- Uniformly bounded continuous linear operators that converge to the
identity on a dense set converge to the identity on every vector. -/
theorem strong_tendsto_of_dense_of_eventually_bounded
    {ι : Type*} {l : Filter ι} (T : ι → H →L[ℂ] H)
    {D : Set H} (hD : Dense D)
    (hconv : ∀ x ∈ D, Tendsto (fun i => T i x) l (𝓝 x))
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ᶠ i in l, ‖T i‖ ≤ M) :
    ∀ x : H, Tendsto (fun i => T i x) l (𝓝 x) := by
  let _ := hM -- The library estimate works for any eventual bound.
  exact ContinuousLinearMap.tendsto_apply_of_dense hD hbound (g := ContinuousLinearMap.id ℂ H) hconv

end Wormholes
