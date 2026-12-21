module

public import Wormholes.HilbertPair

/-!
# Uniqueness from positive-time thermofield double coefficients

For two antiunitaries with the same cylinder coefficients, preimages of
a fixed vector have identical evolutions at every positive time. Taking
the pointwise limit recovers the preimages themselves.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Wormholes.HilbertPair

variable {E K L : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]

/-- The positive-time coefficient identity determines the antiunitary
without a zero-time vector in the tensor product. -/
theorem tfd_unique (p : HilbertPair E K L) (J J' : E ≃ₗᵢ⋆[ℂ] K)
    (T : ℝ → E →L[ℂ] E) (z : ℝ → L)
    (hT : ∀ x, Tendsto (fun t => T t x) (𝓝[>] 0) (𝓝 x))
    (hJ : ∀ t > 0, ∀ x y, inner ℂ (p.pure y (J x)) (z t) = inner ℂ y (T t x))
    (hJ' : ∀ t > 0, ∀ x y, inner ℂ (p.pure y (J' x)) (z t) = inner ℂ y (T t x)) :
    J = J' := by
  apply LinearIsometryEquiv.ext
  intro x
  obtain ⟨x', hx⟩ := J'.surjective (J x)
  have he : x = x' := by
    refine tendsto_nhds_unique_of_eventuallyEq (hT x) (hT x') ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    apply ext_inner_left ℂ
    intro y
    rw [← hJ t ht x y, ← hJ' t ht x' y, hx]
  exact hx.symm.trans (congrArg J' he.symm)

end Wormholes.HilbertPair
