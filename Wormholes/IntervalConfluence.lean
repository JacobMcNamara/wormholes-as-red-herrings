module

public import Wormholes.IntervalEndpointGluingValid
public import Wormholes.IntervalCommuting

/-!
# Enumeration-independent gluing with exact circle multiplicities
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open scoped Classical
variable {α β : Type*}

namespace IntervalGluingData

variable {p : IntervalGluingData α} {L M : List (SignedEndpointPair α)} {S : Finset (SignedEndpointPair α)}

theorem Batch.run_perm (h : p.Batch L) (e : L.Perm M) : p.run L = p.run M := by
  induction e generalizing p with
  | nil => rfl
  | cons x e ih => exact ih h.after
  | swap x y l =>
    simp only [run_cons]
    rw [sew_comm h.valid h.can h.tail.can (h.sep List.mem_cons_self)]
  | trans e _ ih ik => exact (ih h).trans (ik (h.perm e))

theorem Batch.toList_perm (h : p.Batch L) (e : ∀ s, s ∈ S ↔ s ∈ L) :
    S.toList.Perm L :=
  (List.perm_ext_iff_of_nodup S.nodup_toList h.nodup).mpr
    fun s => Finset.mem_toList.trans (e s)

theorem ready_of_batch (h : p.Batch L) (e : ∀ s, s ∈ S ↔ s ∈ L) : p.Ready S :=
  h.perm (h.toList_perm e).symm

theorem glue_eq_run (h : p.Batch L) (e : ∀ s, s ∈ S ↔ s ∈ L) :
    p.glue S = p.run L :=
  (h.run_perm (h.toList_perm e).symm).symm

theorem Ready.run_eq_glue (h : p.Ready S) (hn : L.Nodup)
    (e : ∀ s, s ∈ L ↔ s ∈ S) : p.run L = p.glue S :=
  (Batch.run_perm h ((List.perm_ext_iff_of_nodup S.nodup_toList hn).mpr
    fun s => Finset.mem_toList.trans (e s).symm)).symm

end IntervalGluingData

end Wormholes.PinPair
