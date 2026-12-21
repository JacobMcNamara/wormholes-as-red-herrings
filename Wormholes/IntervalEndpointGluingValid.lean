module

public import Wormholes.IntervalEndpointGluings
public import Wormholes.IntervalValid

/-!
# The exact surviving endpoints after finitely many gluings
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open scoped Classical
variable {α β : Type*}

namespace IntervalGluingData

variable {p : IntervalGluingData α} {L M : List (SignedEndpointPair α)} {s : SignedEndpointPair α}

theorem Batch.after (h : p.Batch (s :: L)) : (p.sew s).Batch L :=
  ⟨h.valid.sew h.can, fun t ht => can_sew h.valid h.can (h.tail.active t ht) (h.sep ht),
    h.tail.separated⟩

theorem Batch.result_valid (h : p.Batch L) : (p.run L).Valid := by
  induction L generalizing p with
  | nil => exact h.valid
  | cons s L ih => exact ih h.after

theorem Batch.result_active (h : p.Batch L) (x : α) :
    (p.run L).mate x ≠ x ↔ (∀ s ∈ L, s.Away x) ∧ p.mate x ≠ x := by
  induction L generalizing p with
  | nil => simp
  | cons s L ih =>
    rw [run_cons, ih h.after, sew_active h.valid h.can]
    simp only [List.forall_mem_cons]
    tauto

theorem Batch.append_after (h : p.Batch (L ++ M)) : (p.run L).Batch M := by
  induction L generalizing p with
  | nil => exact h
  | cons s L ih => exact ih h.after

variable {S : Finset (SignedEndpointPair α)}

theorem Ready.result_valid (h : p.Ready S) : (p.glue S).Valid :=
  Batch.result_valid h

theorem Ready.result_active (h : p.Ready S) (x : α) :
    (p.glue S).mate x ≠ x ↔ (∀ s ∈ S, s.Away x) ∧ p.mate x ≠ x := by
  simpa only [glue, Finset.mem_toList] using Batch.result_active h x

end IntervalGluingData

end Wormholes.PinPair
