module

public import Wormholes.IntervalSuccessive

/-!
# Adding one seam to a finite gluing, in either order
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open scoped Classical
variable {α β : Type*}

namespace IntervalGluingData

variable {p : IntervalGluingData α} {S T : Finset (SignedEndpointPair α)} {s : SignedEndpointPair α}

theorem Ready.after (h : p.Ready (S ∪ T)) (d : Disjoint S T) :
    (p.glue S).Ready T := by
  have hs := h.mono Finset.subset_union_left
  have ht := h.mono Finset.subset_union_right
  refine ready_of hs.result_valid ?_ (fun _ hu _ hv => ht.sep hu hv)
  intro t hit
  have e (s) (his : s ∈ S) : s.Sep t := by
    apply h.sep (Finset.mem_union_left _ his) (Finset.mem_union_right _ hit)
    rintro rfl
    exact Finset.disjoint_left.mp d his hit
  exact ⟨(ht.can hit).1,
    (hs.result_active _).mpr ⟨fun s hi => (e s hi).1,(ht.can hit).2.1⟩,
    (hs.result_active _).mpr ⟨fun s hi => (e s hi).2,(ht.can hit).2.2⟩⟩

theorem glue_disjoint (h : p.Ready (S ∪ T)) (d : Disjoint S T) :
    p.glue (S ∪ T) = (p.glue S).glue T :=
  glue_union (h.mono Finset.subset_union_left) (h.after d)

theorem glue_insert (h : p.Ready (insert s S)) (hs : s ∉ S) :
    p.glue (insert s S) = (p.glue S).sew s := by
  have e : insert s S = S ∪ {s} := by simp
  rw [e] at h ⊢
  rw [glue_disjoint h (by simpa using hs), glue_singleton]

theorem glue_insert_first (h : p.Ready (insert s S)) (hs : s ∉ S) :
    p.glue (insert s S) = (p.sew s).glue S := by
  have e : insert s S = {s} ∪ S := by simp
  rw [e] at h ⊢
  rw [glue_disjoint h (by simpa using hs), glue_singleton]

end IntervalGluingData

end Wormholes.PinPair
