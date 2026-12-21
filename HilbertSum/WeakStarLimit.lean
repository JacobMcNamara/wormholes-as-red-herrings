module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.LocallyConvex.WeakDual
public import Mathlib.Analysis.Normed.Module.DoubleDual

/-!
# Norm limits of weak-star continuous functionals

Weak-star continuous linear functionals on the dual of a Banach space
are evaluations at vectors of the original space. Their image in the
bidual is closed in norm, so a norm-summable family of them again
sums to an evaluation.
-/

@[expose] public section

namespace HilbertSum

open NormedSpace

private theorem weakDual_mem_range {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : StrongDual ℂ (StrongDual ℂ E))
    (h : Continuous fun φ : WeakDual ℂ E => f (WeakDual.toStrongDual φ)) :
    f ∈ (inclusionInDoubleDualLi ℂ (E := E)).toLinearMap.range := by
  let g : StrongDual ℂ (WeakDual ℂ E) :=
    ⟨f.toLinearMap.comp WeakDual.toStrongDual.toLinearMap, h⟩
  obtain ⟨x, hx⟩ := LinearMap.dualEmbedding_surjective (topDualPairing ℂ E) g
  refine ⟨x, ContinuousLinearMap.ext fun φ => ?_⟩
  exact congrArg (fun l => l (StrongDual.toWeakDual φ)) hx

/-- The weak-star continuous elements of the bidual form a norm-closed set. -/
theorem isClosed_weakDual_continuous (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] :
    IsClosed {f : StrongDual ℂ (StrongDual ℂ E) |
      Continuous fun φ : WeakDual ℂ E => f (WeakDual.toStrongDual φ)} := by
  let j := inclusionInDoubleDualLi ℂ (E := E)
  have he : {f : StrongDual ℂ (StrongDual ℂ E) |
      Continuous fun φ : WeakDual ℂ E => f (WeakDual.toStrongDual φ)} = Set.range j := by
    ext f
    constructor
    · exact weakDual_mem_range f
    · rintro ⟨x, rfl⟩
      exact WeakDual.eval_continuous (𝕜 := ℂ) x
  rw [he]
  exact (Isometry.isClosedEmbedding (f := j) j.isometry).isClosed_range

/-- A norm-summable family of weak-star continuous linear functionals
on the dual of a complex Banach space has weak-star continuous sum. -/
theorem continuous_weakDual_tsum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (f : ι → StrongDual ℂ (StrongDual ℂ E)) (hs : Summable f)
    (h : ∀ i, Continuous fun φ : WeakDual ℂ E => f i (WeakDual.toStrongDual φ)) :
    Continuous fun φ : WeakDual ℂ E => ∑' i, f i (WeakDual.toStrongDual φ) := by
  have hsum : Continuous fun φ : WeakDual ℂ E => (∑' i, f i) (WeakDual.toStrongDual φ) := by
    refine (isClosed_weakDual_continuous E).mem_of_tendsto
      (f := fun s : Finset ι => ∑ i ∈ s, f i) (b := Filter.atTop) hs.hasSum ?_
    refine Filter.Eventually.of_forall fun s => ?_
    change Continuous fun φ : WeakDual ℂ E => (∑ i ∈ s, f i) (WeakDual.toStrongDual φ)
    simp only [sum_apply]
    exact continuous_finsetSum _ fun i _ => h i
  exact hsum.congr fun φ =>
    (ContinuousLinearMap.apply ℂ ℂ (WeakDual.toStrongDual φ)).map_tsum hs

end HilbertSum
