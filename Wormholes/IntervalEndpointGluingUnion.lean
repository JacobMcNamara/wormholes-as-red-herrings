module

public import Wormholes.IntervalUnion
public import Wormholes.IntervalConfluence

/-!
# Batches of seams in a disjoint union

Sequential sewing respects either inclusion without extra hypotheses.
For finite sets of seams, compatibility and confluence identify the
possibly different list enumerations used to perform the gluing.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair
open scoped Classical
variable {α β : Type*}

namespace IntervalGluingData

/-- A left batch remains compatible when a valid disjoint diagram is added. -/
theorem Batch.inl {p : IntervalGluingData α} {q : IntervalGluingData β} {L : List (SignedEndpointPair α)}
    (h : p.Batch L) (hq : q.Valid) : (p.sum q).Batch (L.map (SignedEndpointPair.inl β)) where
  valid := h.valid.sum hq
  active := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    exact (sum_can_inl p q s).mpr (h.active s hs)
  separated := by
    rw [List.pairwise_map]
    exact h.separated.imp (fun {s t} hst => (SignedEndpointPair.inl_sep_inl s t).mpr hst)

/-- A right batch remains compatible when a valid disjoint diagram is added. -/
theorem Batch.inr {p : IntervalGluingData α} {q : IntervalGluingData β} {L : List (SignedEndpointPair β)}
    (h : q.Batch L) (hp : p.Valid) : (p.sum q).Batch (L.map (SignedEndpointPair.inr α)) where
  valid := hp.sum h.valid
  active := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    exact (sum_can_inr p q s).mpr (h.active s hs)
  separated := by
    rw [List.pairwise_map]
    exact h.separated.imp (fun {s t} hst => (SignedEndpointPair.inr_sep_inr s t).mpr hst)

/-- Running left seams commutes with disjoint union, for any seam list. -/
theorem run_inl (p : IntervalGluingData α) (q : IntervalGluingData β) (L : List (SignedEndpointPair α)) :
    (p.sum q).run (L.map (SignedEndpointPair.inl β)) = (p.run L).sum q := by
  induction L generalizing p with
  | nil => rfl
  | cons s L ih => rw [List.map_cons, run_cons, sew_inl, ih, run_cons]

/-- Running right seams commutes with disjoint union, for any seam list. -/
theorem run_inr (p : IntervalGluingData α) (q : IntervalGluingData β) (L : List (SignedEndpointPair β)) :
    (p.sum q).run (L.map (SignedEndpointPair.inr α)) = p.sum (q.run L) := by
  induction L generalizing q with
  | nil => rfl
  | cons s L ih => rw [List.map_cons, run_cons, sew_inr, ih, run_cons]

private theorem inl_image_mem (S : Finset (SignedEndpointPair α)) (t : SignedEndpointPair (α ⊕ β)) :
    t ∈ S.image (SignedEndpointPair.inl β) ↔ t ∈ S.toList.map (SignedEndpointPair.inl β) := by
  simp only [Finset.mem_image, List.mem_map, Finset.mem_toList]

private theorem inr_image_mem (S : Finset (SignedEndpointPair β)) (t : SignedEndpointPair (α ⊕ β)) :
    t ∈ S.image (SignedEndpointPair.inr α) ↔ t ∈ S.toList.map (SignedEndpointPair.inr α) := by
  simp only [Finset.mem_image, List.mem_map, Finset.mem_toList]

/-- A ready left gluing remains ready after adding a valid right component. -/
theorem Ready.inl {p : IntervalGluingData α} {q : IntervalGluingData β} {S : Finset (SignedEndpointPair α)}
    (h : p.Ready S) (hq : q.Valid) : (p.sum q).Ready (S.image (SignedEndpointPair.inl β)) :=
  ready_of_batch (Batch.inl h hq) (inl_image_mem S)

/-- A ready right gluing remains ready after adding a valid left component. -/
theorem Ready.inr {p : IntervalGluingData α} {q : IntervalGluingData β} {S : Finset (SignedEndpointPair β)}
    (h : q.Ready S) (hp : p.Valid) : (p.sum q).Ready (S.image (SignedEndpointPair.inr α)) :=
  ready_of_batch (Batch.inr h hp) (inr_image_mem S)

/-- Gluing a finite set of left seams preserves the right component. -/
theorem glue_inl (p : IntervalGluingData α) (q : IntervalGluingData β) (S : Finset (SignedEndpointPair α))
    (h : p.Ready S) (hq : q.Valid) :
    (p.sum q).glue (S.image (SignedEndpointPair.inl β)) = (p.glue S).sum q := by
  rw [glue_eq_run (Batch.inl h hq) (inl_image_mem S), run_inl]
  rfl

/-- Gluing a finite set of right seams preserves the left component. -/
theorem glue_inr (p : IntervalGluingData α) (q : IntervalGluingData β) (S : Finset (SignedEndpointPair β))
    (h : q.Ready S) (hp : p.Valid) :
    (p.sum q).glue (S.image (SignedEndpointPair.inr α)) = p.sum (q.glue S) := by
  rw [glue_eq_run (Batch.inr h hp) (inr_image_mem S), run_inr]
  rfl

end IntervalGluingData
end Wormholes.PinPair
