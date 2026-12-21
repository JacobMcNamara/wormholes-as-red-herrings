module

public import Wormholes.IntervalComposition
public import Wormholes.IntervalInsert

/-!
# The cylinder and its partially sewn endpoint positions
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open scoped Classical
variable {α β : Type*}

open SignModel
variable {γ δ : Type*}

namespace IntervalDiagram
/-- Each incoming point goes straight to the like-labelled outgoing point. -/
def ident (α : Type*) : IntervalBordism α α where
  gluingData := ⟨Sum.swap, Sum.elim (fun _ => 1) (fun _ => -1), 1⟩
  valid := by
    constructor
    · rintro (x|x) <;> rfl
    · rintro (x|x) h <;> cases h
    · rintro (x|x) _ <;> simp
  full := by rintro (x|x) <;> simp

namespace Cylinder

abbrev Space (α β : Type*) := (α ⊕ β) ⊕ (β ⊕ β)

def pos (α : Type*) (S : Finset β) : α ⊕ β → Space α β
  | .inl x => .inl (.inl x)
  | .inr b => if b ∈ S then .inr (.inr b) else .inl (.inr b)

@[simp] theorem pos_empty (α β : Type*) :
    pos α (∅ : Finset β) = Sum.inl := by funext x; cases x <;> simp [pos]

@[simp] theorem pos_all (α β : Type*) [Finite β] :
    pos α (points β) = outer α β β := by funext x; cases x <;> simp [pos, outer]

theorem pos_update (α : Type*) (S : Finset β) (b : β) :
    pos α (insert b S) = Function.update (pos α S) (.inr b) (.inr (.inr b)) := by
  funext x
  rcases x with x | c
  · simp [pos]
  · by_cases hc : c = b
    · subst c; simp [pos]
    · simp [pos, hc]

theorem fresh_input (α : Type*) (S : Finset β) (b : β) :
    (Sum.inr (Sum.inl b) : Space α β) ∉ Set.range (pos α S) := by
  rintro ⟨x|x,h⟩ <;> simp [pos] at h
  split at h <;> cases h

theorem fresh_output (α : Type*) {S : Finset β} {b : β} (hb : b ∉ S) :
    (Sum.inr (Sum.inr b) : Space α β) ∉ Set.range (pos α S) := by
  rintro ⟨x|x,h⟩ <;> simp [pos] at h
  split at h
  · exact hb ((Sum.inr.inj (Sum.inr.inj h)) ▸ (by assumption : x ∈ S))
  · cases h

def stage (f : IntervalBordism α β) (S : Finset β) : IntervalGluingData (Space α β) :=
  (f.gluingData.sum (ident β).gluingData).glue (S.image (middle α β))

variable [Finite β] (f : IntervalBordism α β) (S : Finset β)

theorem ready : (f.gluingData.sum (ident β).gluingData).Ready (S.image (middle α β)) :=
  (joins_ready (ident β) f).mono (Finset.image_mono (middle α β) (show S ⊆ points β from fun {x} _ =>
    mem_points x))

theorem step {b : β} (hb : b ∉ S) :
    stage f (insert b S) = (stage f S).sew (middle α β b) := by
  have hr := ready f (insert b S)
  rw [Finset.image_insert] at hr
  unfold stage
  rw [Finset.image_insert, IntervalGluingData.glue_insert hr]
  intro hm
  obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hm
  have he' : i = b := Sum.inr.inj (Sum.inl.inj (congrArg SignedEndpointPair.leftEndpoint he))
  exact hb (he' ▸ hi)

end Cylinder

end IntervalDiagram

end Wormholes.PinPair
