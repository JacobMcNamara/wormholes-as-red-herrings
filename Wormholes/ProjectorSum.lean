module

public import Wormholes.ProjectorJoin

/-!
# Orthogonal sums of double-commutant projections

The sum is indexed by an arbitrary set and converges along the net of finite
subsets. No countability or finite-dimensional hypothesis is imposed.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {A : Obj}
  (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)

/-- Pairwise orthogonal projections sum strongly to their join. -/
theorem hasSum_projectorJoin (s : Set (bordisms.LeftFamily partitionFunction A A))
    (hs : ∀ p ∈ s, IsProjector partitionFunction traceFolds p) (horth : s.Pairwise Orthogonal)
    (X : Obj) (x : bordisms.HSHom partitionFunction X A) :
    HasSum (fun q : s => q.val X x) (projectorJoin partitionFunction s X x) := by
  classical
  let V : Finset s → Submodule ℂ (bordisms.HSHom partitionFunction X A) := fun t =>
    (⨆ q ∈ t, (q.val X).range).topologicalClosure
  have (t : Finset s) : CompleteSpace (V t) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hmono : Monotone V := by
    intro t u htu
    apply Submodule.topologicalClosure_mono
    exact iSup_le fun q => iSup_le fun hq => le_iSup_of_le q
      (le_iSup_of_le (htu hq) le_rfl)
  have hfinite (t : Finset s) :
      (V t).starProjection x = ∑ q ∈ t, q.val X x := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · apply (V t).sum_mem
      intro q hq
      have hq' : (q.val X).range ≤ ⨆ j ∈ t, (j.val X).range :=
        le_iSup_of_le q (le_iSup_of_le hq le_rfl)
      exact (Submodule.le_topologicalClosure _) (hq' ⟨x, rfl⟩)
    · have hzero (q : s) (hq : q ∈ t) :
          q.val X (x - ∑ j ∈ t, j.val X x) = 0 := by
        rw [map_sub, map_sum, Finset.sum_eq_single_of_mem q hq]
        · exact sub_eq_zero.mpr ((hs q.val q.property).idem X x).symm
        · intro j hj hjq
          exact horth q.property j.property
            (fun h => hjq (Subtype.ext h).symm) X x
      have hle : V t ≤
          (innerSL ℂ (x - ∑ j ∈ t, j.val X x)).ker := by
        apply Submodule.topologicalClosure_minimal
        · refine iSup_le fun q => iSup_le fun hq => ?_
          rintro y ⟨z, rfl⟩
          change inner ℂ (x - ∑ j ∈ t, j.val X x) (q.val X z) = 0
          rw [← (q.val X).adjoint_inner_left, (hs q.val q.property).self,
            hzero q hq, inner_zero_left]
        · exact ContinuousLinearMap.isClosed_ker _
      intro y hy
      exact hle hy
  have hsup : (⨆ t, V t).topologicalClosure = projectorJoinSpace partitionFunction s X := by
    apply le_antisymm
    · apply Submodule.topologicalClosure_minimal
      · refine iSup_le fun t => ?_
        apply Submodule.topologicalClosure_minimal
        · exact iSup_le fun q => iSup_le fun _ =>
            range_le_projectorJoinSpace partitionFunction s q.property X
        · exact Submodule.isClosed_topologicalClosure _
      · exact Submodule.isClosed_topologicalClosure _
    · apply Submodule.topologicalClosure_minimal
      · refine iSup_le fun q => ?_
        have hq : (q.val X).range ≤ V {q} := by
          simpa [V] using (Submodule.le_topologicalClosure (q.val X).range)
        exact hq.trans ((le_iSup V {q}).trans (Submodule.le_topologicalClosure _))
      · exact Submodule.isClosed_topologicalClosure _
  have hlim := Submodule.starProjection_tendsto_closure_iSup V hmono x
  change Filter.Tendsto (fun t : Finset s => ∑ q ∈ t, q.val X x) Filter.atTop
    (nhds ((projectorJoinSpace partitionFunction s X).starProjection x))
  simpa only [hfinite, hsup] using hlim

end Wormholes.TracePairingData
