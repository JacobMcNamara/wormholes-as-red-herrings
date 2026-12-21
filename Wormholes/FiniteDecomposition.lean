module

public import Wormholes.ProjectorTraceInequality

/-!
# Finite decomposition of Hilbert-represented projections

The trace gap bounds the number of nonzero orthogonal pieces that can be
removed from a projection represented by a Hilbert arrow. Induction on a
natural bound for the squared Hilbert norm therefore decomposes the
projection as a finite orthogonal sum of minimal projections. The zero
projection is represented by the empty sum.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {A : Obj}
  (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)

/-- A natural upper bound for the squared Hilbert norm also bounds the
number of minimal projections needed in the decomposition. -/
theorem finite_decomposition_of_trace_le (n : ℕ) {leftFamily : bordisms.LeftFamily partitionFunction A A}
    (hp : IsProjector partitionFunction traceFolds leftFamily) {a : bordisms.HSHom partitionFunction A A}
    (ha : regularL partitionFunction traceFolds a = leftFamily) (hb : ‖a‖ ^ 2 ≤ n) :
    ∃ s : Finset (bordisms.LeftFamily partitionFunction A A),
      (∀ q ∈ s, MinimalProjector partitionFunction traceFolds q ∧ Under q leftFamily) ∧
      (s : Set (bordisms.LeftFamily partitionFunction A A)).Pairwise Orthogonal ∧
      ∑ q ∈ s, q = leftFamily ∧ s.card ≤ n := by
  classical
  induction n generalizing leftFamily a with
  | zero =>
    have hpzero : leftFamily = 0 := by
      by_contra hn
      have hnorm := projector_norm_one_le partitionFunction traceFolds hp hn ha
      norm_num at hb
      norm_num [hb] at hnorm
    exact ⟨∅, by simp, by simp, by simpa only [Finset.sum_empty] using hpzero.symm, by simp⟩
  | succ n ih =>
    by_cases hpzero : leftFamily = 0
    · exact ⟨∅, by simp, by simp, by simpa only [Finset.sum_empty] using hpzero.symm, by simp⟩
    obtain ⟨q, hq, hqp⟩ := exists_minimalProjector_le_of_hs partitionFunction traceFolds hp hpzero ha
    have he : regularL partitionFunction traceFolds (a - q A a) = leftFamily - q := by
      calc
        _ = regularL partitionFunction traceFolds a - regularL partitionFunction traceFolds (q A a) := by
          funext X
          simp only [regularL, map_sub, Pi.sub_apply]
        _ = leftFamily - q := by rw [ha, projector_subvector partitionFunction traceFolds hq.1 hqp hp ha]
    have hgap := projector_trace_gap partitionFunction traceFolds hp hq.1 hqp hq.2.1 ha
    have hbound : ‖a - q A a‖ ^ 2 ≤ n := by
      push_cast at hb
      linarith
    obtain ⟨s, hs, horth, hsum, hcard⟩ := ih (hp.sub hq.1 hqp) he hbound
    have hqs : ∀ r ∈ s, Orthogonal q r := by
      intro r hr
      exact (hqp.orthogonal_sub hp hq.1).under_left (hs r hr).2
    have hqnot : q ∉ s := by
      intro hmem
      exact (hqs q hmem).ne_of_nonzero hq.1 hq.2.1 rfl
    refine ⟨insert q s, ?_, ?_, ?_, ?_⟩
    · intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact ⟨hq, hqp⟩
      · exact ⟨(hs r hr).1, (hs r hr).2.trans (hqp.sub_under hp)⟩
    · intro r hr t ht hrt
      by_cases hrq : r = q
      · have htq : t ≠ q := fun h => hrt (hrq.trans h.symm)
        rw [hrq]
        exact hqs t ((Finset.mem_insert.mp ht).resolve_left htq)
      · have hrs : r ∈ s := (Finset.mem_insert.mp hr).resolve_left hrq
        by_cases htq : t = q
        · rw [htq]
          exact (hqs r hrs).symm hq.1 (hs r hrs).1.1
        · exact horth hrs ((Finset.mem_insert.mp ht).resolve_left htq) hrt
    · rw [Finset.sum_insert hqnot, hsum]
      abel
    · rw [Finset.card_insert_of_notMem hqnot]
      exact Nat.succ_le_succ hcard

/-- Every projection represented by a Hilbert arrow is a finite orthogonal
sum of minimal subprojections, without any finite-dimensionality assumption
on the ambient Hilbert spaces. -/
theorem finite_decomposition_of_regular {leftFamily : bordisms.LeftFamily partitionFunction A A}
    (hp : IsProjector partitionFunction traceFolds leftFamily) {a : bordisms.HSHom partitionFunction A A}
      (ha : regularL partitionFunction traceFolds a = leftFamily) :
    ∃ s : Finset (bordisms.LeftFamily partitionFunction A A),
      (∀ q ∈ s, MinimalProjector partitionFunction traceFolds q ∧ Under q leftFamily) ∧
      (s : Set (bordisms.LeftFamily partitionFunction A A)).Pairwise Orthogonal ∧ ∑ q ∈ s, q = leftFamily := by
  obtain ⟨n, hn⟩ := exists_nat_gt (‖a‖ ^ 2)
  obtain ⟨s, hs, horth, hsum, _⟩ := finite_decomposition_of_trace_le partitionFunction traceFolds n hp ha hn.le
  exact ⟨s, hs, horth, hsum⟩

end Wormholes.TracePairingData
