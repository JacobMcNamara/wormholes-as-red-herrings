module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Strong sums of orthogonal projections

A family of mutually orthogonal projections on a complex Hilbert space
sums strongly to the orthogonal projection onto the closed span of the
ranges.  The net runs over finite subsets of an arbitrary index type.
-/

@[expose] public noncomputable section

namespace Wormholes

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Arbitrary pairwise orthogonal projections admit a contractive, self-adjoint
idempotent sum which fixes the range of every summand. -/
theorem exists_orthogonal_sum (p : ι → H →L[ℂ] H)
    (hp : ∀ i, (p i).comp (p i) = p i)
    (hs : ∀ i, (p i).adjoint = p i)
    (ho : ∀ i j, i ≠ j → (p i).comp (p j) = 0) :
    ∃ q : H →L[ℂ] H, q.comp q = q ∧ q.adjoint = q ∧ ‖q‖ ≤ 1 ∧
      (∀ i, q.comp (p i) = p i) ∧ (∀ x, HasSum (fun i => p i x) (q x)) := by
  classical
  let V : Finset ι → Submodule ℂ H := fun t =>
    (⨆ i ∈ t, (p i).range).topologicalClosure
  have (t : Finset ι) : CompleteSpace (V t) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hmono : Monotone V := by
    intro t u htu
    apply Submodule.topologicalClosure_mono
    exact iSup_le fun i => iSup_le fun hi => le_iSup_of_le i
      (le_iSup_of_le (htu hi) le_rfl)
  have hrange {i : ι} {t : Finset ι} (hi : i ∈ t) : (p i).range ≤ V t :=
    (show (p i).range ≤ ⨆ j ∈ t, (p j).range from
      le_iSup_of_le i (le_iSup_of_le hi le_rfl)).trans (Submodule.le_topologicalClosure _)
  let W := (⨆ t, V t).topologicalClosure
  have : CompleteSpace W := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  refine ⟨W.starProjection, ?_, (isSelfAdjoint_starProjection W).adjoint_eq,
    W.starProjection_norm_le, ?_, ?_⟩
  · exact ContinuousLinearMap.ext fun x => Submodule.starProjection_eq_self_iff.mpr
      (Submodule.starProjection_apply_mem W x)
  · intro i
    have hle : (p i).range ≤ W :=
      (hrange (Finset.mem_singleton_self i)).trans
        ((le_iSup V {i}).trans (Submodule.le_topologicalClosure _))
    exact ContinuousLinearMap.ext fun x =>
      Submodule.starProjection_eq_self_iff.mpr (hle ⟨x, rfl⟩)
  · intro x
    have hfinite (t : Finset ι) : (V t).starProjection x = ∑ i ∈ t, p i x := by
      apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      · exact (V t).sum_mem fun i hi => hrange hi ⟨x, rfl⟩
      · have hzero (i : ι) (hi : i ∈ t) : p i (x - ∑ j ∈ t, p j x) = 0 := by
          rw [map_sub, map_sum, Finset.sum_eq_single_of_mem i hi]
          · exact sub_eq_zero.mpr (DFunLike.congr_fun (hp i) x).symm
          · intro j _ hji
            exact DFunLike.congr_fun (ho i j (Ne.symm hji)) x
        have hle : V t ≤ (innerSL ℂ (x - ∑ j ∈ t, p j x)).ker := by
          apply Submodule.topologicalClosure_minimal
          · refine iSup_le fun i => iSup_le fun hi => ?_
            rintro _ ⟨z, rfl⟩
            change inner ℂ (x - ∑ j ∈ t, p j x) (p i z) = 0
            rw [← (p i).adjoint_inner_left, hs, hzero i hi, inner_zero_left]
          · exact ContinuousLinearMap.isClosed_ker _
        exact fun _ hy => hle hy
    have hlim := Submodule.starProjection_tendsto_closure_iSup V hmono x
    change Filter.Tendsto (fun t : Finset ι => ∑ i ∈ t, p i x) Filter.atTop
      (nhds (W.starProjection x))
    simpa only [hfinite] using hlim

end Wormholes
