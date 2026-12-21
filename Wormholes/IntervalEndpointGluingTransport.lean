module

public import Wormholes.IntervalEndpointGluingValid
public import Wormholes.IntervalTransport
public import Wormholes.IntervalConfluence

/-!
# Signed transport of finite seam families

For lists the order is preserved by transport. For finite sets the two
lists used to evaluate the gluings can have different orders, so we
compare them using confluence.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open SignModel
open scoped Classical

variable {α β : Type*}

namespace SignedEndpointPair

@[simp] theorem transport_inv (s : SignedEndpointPair α) (f : Signed α β) :
    (s.transport f).transport (Signed.inv f) = s := by
  rw [← transport_comp, Signed.inv_comp, transport_ident]

theorem transport_injective (f : Signed α β) :
    Function.Injective (fun s : SignedEndpointPair α => s.transport f) :=
  Function.LeftInverse.injective (g := fun t : SignedEndpointPair β => t.transport (Signed.inv f))
    (fun s => s.transport_inv f)

end SignedEndpointPair

namespace IntervalGluingData

variable {p : IntervalGluingData α} {L : List (SignedEndpointPair α)} {S : Finset (SignedEndpointPair α)}

theorem Batch.transport (h : p.Batch L) (f : Signed α β) :
    (p.transport f).Batch (L.map fun s => s.transport f) where
  valid := h.valid.transport f
  active := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    exact (p.transport_can s f).mpr (h.active s hs)
  separated := by
    rw [List.pairwise_map]
    exact h.separated.imp (fun {s t} hs => (s.transport_sep t f).mpr hs)

@[simp] theorem transport_batch (p : IntervalGluingData α) (L : List (SignedEndpointPair α)) (f : Signed α β) :
    (p.transport f).Batch (L.map fun s => s.transport f) ↔ p.Batch L := by
  refine ⟨fun h => ?_, fun h => h.transport f⟩
  simpa [List.map_map, Function.comp_def] using h.transport (Signed.inv f)

theorem transport_run (p : IntervalGluingData α) (L : List (SignedEndpointPair α)) (f : Signed α β) (h : p.Batch L) :
    (p.run L).transport f = (p.transport f).run (L.map fun s => s.transport f) := by
  induction L generalizing p with
  | nil => rfl
  | cons s L ih =>
    rw [run_cons, List.map_cons, run_cons, ih _ h.after, p.transport_sew s f h.valid]

private theorem image_mem_map (S : Finset (SignedEndpointPair α)) (f : Signed α β) (t : SignedEndpointPair β) :
    t ∈ S.image (fun s => s.transport f) ↔ t ∈ S.toList.map (fun s => s.transport f) := by
  simp only [Finset.mem_image, List.mem_map, Finset.mem_toList]

theorem Ready.transport (h : p.Ready S) (f : Signed α β) :
    (p.transport f).Ready (S.image fun s => s.transport f) :=
  ready_of_batch (Batch.transport h f) (image_mem_map S f)

@[simp] theorem transport_ready (p : IntervalGluingData α) (S : Finset (SignedEndpointPair α)) (f : Signed α β) :
    (p.transport f).Ready (S.image fun s => s.transport f) ↔ p.Ready S := by
  refine ⟨fun h => ?_, fun h => h.transport f⟩
  simpa [Finset.image_image, Function.comp_def] using h.transport (Signed.inv f)

theorem transport_glue (p : IntervalGluingData α) (S : Finset (SignedEndpointPair α)) (f : Signed α β) (h : p.Ready S) :
    (p.glue S).transport f = (p.transport f).glue (S.image fun s => s.transport f) := by
  change (p.run S.toList).transport f = _
  rw [transport_run p S.toList f h]
  exact (glue_eq_run (Batch.transport h f) (image_mem_map S f)).symm

end IntervalGluingData
end Wormholes.PinPair
