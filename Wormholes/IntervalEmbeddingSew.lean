module

public import Wormholes.IntervalEmbedding
public import Wormholes.IntervalEndpointGluingValid
public import Wormholes.IntervalConfluence

/-!
# Sewing and gluing after embedding the set of endpoints

Inactive points outside the image are never affected by mapped seams.
Sewing and ordered runs therefore commute with padding without validity
assumptions. Compatible finite seam sets also commute with padding, using
enumeration independence of gluing.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open scoped Classical
variable {α β : Type*}

namespace SignedEndpointPair

/-- Map the two endpoints of a seam along an embedding, retaining its sign. -/
def map (s : SignedEndpointPair α) (e : α ↪ β) : SignedEndpointPair β := ⟨e s.leftEndpoint, e s.rightEndpoint,
    s.gluingSign⟩

@[simp] theorem map_leftEndpoint (s : SignedEndpointPair α) (e : α ↪ β) : (s.map e).leftEndpoint = e s.leftEndpoint := rfl
@[simp] theorem map_rightEndpoint (s : SignedEndpointPair α) (e : α ↪ β) : (s.map e).rightEndpoint = e s.rightEndpoint := rfl
@[simp] theorem map_gluingSign (s : SignedEndpointPair α) (e : α ↪ β) : (s.map e).gluingSign = s.gluingSign := rfl

@[simp] theorem map_away (s : SignedEndpointPair α) (e : α ↪ β) (x : α) :
    (s.map e).Away (e x) ↔ s.Away x := by
  simp [Away, e.injective.eq_iff]

@[simp] theorem map_sep (s t : SignedEndpointPair α) (e : α ↪ β) :
    (s.map e).Sep (t.map e) ↔ s.Sep t := by
  simp [Sep]

theorem map_injective (e : α ↪ β) : Function.Injective (fun s : SignedEndpointPair α => s.map e) := by
  intro s t he
  apply SignedEndpointPair.ext
  · exact e.injective (congrArg SignedEndpointPair.leftEndpoint he)
  · exact e.injective (congrArg SignedEndpointPair.rightEndpoint he)
  · exact congrArg (fun z : SignedEndpointPair β => z.gluingSign) he

end SignedEndpointPair

namespace IntervalGluingData

@[simp] theorem pad_can (p : IntervalGluingData α) (s : SignedEndpointPair α) (e : α ↪ β) :
    (p.pad e).CanGlue (s.map e) ↔ p.CanGlue s := by
  simp [CanGlue, e.injective.eq_iff]

@[simp] theorem pad_extra (p : IntervalGluingData α) (s : SignedEndpointPair α) (e : α ↪ β) :
    (p.pad e).extra (s.map e) = p.extra s := by
  simp [extra, e.injective.eq_iff]

/-- A single sewing commutes with adding inactive points. -/
theorem pad_sew (p : IntervalGluingData α) (s : SignedEndpointPair α) (e : α ↪ β) :
    (p.sew s).pad e = (p.pad e).sew (s.map e) := by
  apply IntervalGluingData.ext
  · funext x
    by_cases hx : x ∈ Set.range e
    · obtain ⟨y, rfl⟩ := hx
      rw [pad_mate]
      by_cases ha : s.Away y <;> by_cases hl : p.mate y = s.leftEndpoint <;>
        by_cases hr : p.mate y = s.rightEndpoint <;>
        simp [sew, ha, hl, hr, e.injective.eq_iff]
      split_ifs <;> rfl
    · have hl : x ≠ e s.leftEndpoint := fun he => hx ⟨s.leftEndpoint, he.symm⟩
      have hr : x ≠ e s.rightEndpoint := fun he => hx ⟨s.rightEndpoint, he.symm⟩
      rw [pad_mate_out _ _ hx]
      simp [sew, SignedEndpointPair.Away, hl, hr, pad_mate_out p e hx]
  · funext x
    by_cases hx : x ∈ Set.range e
    · obtain ⟨y, rfl⟩ := hx
      rw [pad_weight]
      simp [sew, e.injective.eq_iff]
    · have hl : x ≠ e s.leftEndpoint := fun he => hx ⟨s.leftEndpoint, he.symm⟩
      have hr : x ≠ e s.rightEndpoint := fun he => hx ⟨s.rightEndpoint, he.symm⟩
      rw [pad_weight_out _ _ hx]
      simp [sew, SignedEndpointPair.Away, hl, hr, pad_mate_out p e hx, pad_weight_out p e hx]
  · simp [sew]

/-- Ordered runs commute with padding, even before imposing compatibility. -/
theorem pad_run (p : IntervalGluingData α) (L : List (SignedEndpointPair α)) (e : α ↪ β) :
    (p.run L).pad e = (p.pad e).run (L.map fun s => s.map e) := by
  induction L generalizing p with
  | nil => rfl
  | cons s L ih =>
    rw [run_cons, List.map_cons, run_cons, ih, pad_sew]

variable {p : IntervalGluingData α} {L : List (SignedEndpointPair α)} {S : Finset (SignedEndpointPair α)}

/-- Embedding all endpoints preserves compatibility of an ordered batch. -/
theorem Batch.pad (h : p.Batch L) (e : α ↪ β) :
    (p.pad e).Batch (L.map fun s => s.map e) where
  valid := h.valid.pad e
  active := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    exact (p.pad_can s e).mpr (h.active s hs)
  separated := by
    rw [List.pairwise_map]
    exact h.separated.imp (fun {s t} hs => (s.map_sep t e).mpr hs)

private theorem pad_image_mem_map (S : Finset (SignedEndpointPair α)) (e : α ↪ β) (t : SignedEndpointPair β) :
    t ∈ S.image (fun s => s.map e) ↔ t ∈ S.toList.map (fun s => s.map e) := by
  simp only [Finset.mem_image, List.mem_map, Finset.mem_toList]

/-- Embedding endpoints preserves compatibility of a finite seam set. -/
theorem Ready.pad (h : p.Ready S) (e : α ↪ β) :
    (p.pad e).Ready (S.image fun s => s.map e) :=
  ready_of_batch (Batch.pad h e) (pad_image_mem_map S e)

/-- Compatible finite gluing commutes with adding inactive endpoints. -/
theorem pad_glue (p : IntervalGluingData α) (S : Finset (SignedEndpointPair α)) (e : α ↪ β) (h : p.Ready S) :
    (p.glue S).pad e = (p.pad e).glue (S.image fun s => s.map e) := by
  change (p.run S.toList).pad e = _
  rw [pad_run]
  exact (glue_eq_run (Batch.pad h e) (pad_image_mem_map S e)).symm

end IntervalGluingData
end Wormholes.PinPair
