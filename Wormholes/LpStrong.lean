module

public import Wormholes.StrongContinuity

/-!
# Strong convergence on a Hilbert direct sum

Convergence on each single coordinate extends first to finite sums and
then, under an eventual uniform operator bound, to every vector.
-/

@[expose] public noncomputable section

open Filter
open scoped Classical Topology

namespace Wormholes

/-- An eventually uniformly bounded operator net on a Hilbert sum
converges strongly to the identity if it does so on every coordinate. -/
theorem lp_strong_of_uniform {ι : Type*} [DecidableEq ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
    [∀ i, CompleteSpace (E i)] {α : Type*} (l : Filter α)
    (T : α → lp E 2 →L[ℂ] lp E 2)
    (h : ∃ M : ℝ, ∀ᶠ t in l, ‖T t‖ ≤ M)
    (hs : ∀ i (x : E i),
      Tendsto (fun t => T t (lp.single 2 i x)) l (𝓝 (lp.single 2 i x)))
    (x : lp E 2) : Tendsto (fun t => T t x) l (𝓝 x) := by
  let D : Set (lp E 2) := {y | ∃ s : Finset ι, ∃ f : ∀ i, E i,
    y = ∑ i ∈ s, lp.single 2 i (f i)}
  have hD : Dense D := by
    intro y
    apply mem_closure_of_tendsto (lp.hasSum_single ENNReal.ofNat_ne_top y)
    exact Eventually.of_forall (fun s => ⟨s, fun i => y i, rfl⟩)
  have hconv : ∀ y ∈ D, Tendsto (fun t => T t y) l (𝓝 y) := by
    rintro y ⟨s, f, rfl⟩
    simpa only [map_sum] using tendsto_finsetSum s (fun i _ => hs i (f i))
  obtain ⟨M, hM⟩ := h
  exact tendsto_strong_of_dense_bound T (ContinuousLinearMap.id ℂ (lp E 2)) hD hconv
    (M := max 0 M) (le_max_left _ _)
    (hM.mono (fun _ ht => ht.trans (le_max_right _ _))) x

end Wormholes
