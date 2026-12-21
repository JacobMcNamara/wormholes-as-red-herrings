module

public import Wormholes.IntervalConfluence

/-!
# Gluing in stages and recovering disjointness from the surviving endpoints
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open scoped Classical
variable {α β : Type*}

namespace IntervalGluingData

variable {p : IntervalGluingData α} {L M : List (SignedEndpointPair α)} {S T : Finset (SignedEndpointPair α)}
    {s t : SignedEndpointPair α}

theorem Batch.append (h : p.Batch L) (k : (p.run L).Batch M) : p.Batch (L ++ M) := by
  have live (t) (ht : t ∈ M) :=
    And.intro ((h.result_active _).mp (k.active t ht).2.1)
      ((h.result_active _).mp (k.active t ht).2.2)
  refine ⟨h.valid, ?_, List.pairwise_append.mpr ⟨h.separated,k.separated,?_⟩⟩
  · intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact h.active _ ht
    · exact ⟨(k.active _ ht).1,(live t ht).1.2,(live t ht).2.2⟩
  · exact fun s hs t ht => ⟨(live t ht).1.1 s hs,(live t ht).2.1 s hs⟩

theorem Ready.can (h : p.Ready S) (hs : s ∈ S) : p.CanGlue s :=
  (show p.Batch S.toList from h).active s (Finset.mem_toList.mpr hs)

theorem Ready.sep (h : p.Ready S) (hs : s ∈ S) (ht : t ∈ S) (hn : s ≠ t) : s.Sep t := by
  let : Std.Symm (SignedEndpointPair.Sep (α := α)) := ⟨fun _ _ e => e.symm⟩
  exact (show p.Batch S.toList from h).separated.forall
    (Finset.mem_toList.mpr hs) (Finset.mem_toList.mpr ht) hn

theorem Ready.mono (h : p.Ready S) (e : T ⊆ S) : p.Ready T :=
  ready_of (Batch.valid h) (fun _ ht => h.can (e ht))
    (fun _ hs _ ht => h.sep (e hs) (e ht))

theorem Ready.union (h : p.Ready S) (k : (p.glue S).Ready T) : p.Ready (S ∪ T) :=
  ready_of_batch (Batch.append h k) (by simp)

theorem glue_union (h : p.Ready S) (k : (p.glue S).Ready T) :
    p.glue (S ∪ T) = (p.glue S).glue T :=
  (glue_eq_run (Batch.append h k) (S := S ∪ T) (by simp)).trans (run_append _ _ _)

theorem Ready.exchange (h : p.Ready S) (k : (p.glue S).Ready T) :
    (p.glue T).Ready S :=
  ((Batch.append h k).perm List.perm_append_comm).append_after

theorem glue_comm (h : p.Ready S) (k : (p.glue S).Ready T) :
    (p.glue S).glue T = (p.glue T).glue S := by
  rw [← glue_union h k, Finset.union_comm,
    glue_union (Batch.append h k).append_right (h.exchange k)]

@[simp] theorem glue_empty (p : IntervalGluingData α) : p.glue ∅ = p := by simp [glue]

@[simp] theorem glue_singleton (p : IntervalGluingData α) (s : SignedEndpointPair α) : p.glue {s} = p.sew s := by
  simp [glue]

end IntervalGluingData

end Wormholes.PinPair
