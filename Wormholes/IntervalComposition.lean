module

public import Wormholes.IntervalDiagram
public import Wormholes.IntervalExtract

/-!
# Gluing over every point of a common finite boundary
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open scoped Classical
variable {α β : Type*}

open SignModel
variable {γ δ : Type*}

namespace IntervalDiagram
open Function.Embedding

/-- The two outer boundary components in the disjoint total space. -/
def outer (α β γ : Type*) : (α ⊕ γ) ↪ ((α ⊕ β) ⊕ (β ⊕ γ)) :=
  sumMap inl inr

/-- Composition identifies an outgoing end with an incoming one, with no twist. -/
def middle (α γ : Type*) (b : β) : SignedEndpointPair ((α ⊕ β) ⊕ (β ⊕ γ)) :=
  ⟨.inl (.inr b),.inr (.inl b),1⟩

def joins (α β γ : Type*) [Finite β] : Finset (SignedEndpointPair ((α ⊕ β) ⊕ (β ⊕ γ))) :=
  (points β).image (middle α γ)

variable [Finite β] (g : IntervalBordism β γ) (f : IntervalBordism α β)

theorem joins_ready : (f.sum g).gluingData.Ready (joins α β γ) := by
  apply ready_image
  · intro x; exact Sum.inl_ne_inr
  · intro x y h
    simp [middle, SignedEndpointPair.Sep, SignedEndpointPair.Away, h.symm]

theorem outer_range (x : (α ⊕ β) ⊕ (β ⊕ γ)) :
    (∀ s ∈ joins α β γ, s.Away x) ↔ x ∈ Set.range (outer α β γ) := by
  simp only [joins, Finset.forall_mem_image, mem_points, forall_const]
  rcases x with ((a|b)|(b|c))
  · exact iff_of_true (by simp [middle, SignedEndpointPair.Away]) ⟨.inl a,rfl⟩
  · refine iff_of_false (by intro h; exact (@h b).1 rfl) ?_
    rintro ⟨a|c,h⟩ <;> simp [outer] at h
  · refine iff_of_false (by intro h; exact (@h b).2 rfl) ?_
    rintro ⟨a|c,h⟩ <;> simp [outer] at h
  · exact iff_of_true (by simp [middle, SignedEndpointPair.Away]) ⟨.inr c,rfl⟩

theorem remaining (x : (α ⊕ β) ⊕ (β ⊕ γ)) :
    ((f.sum g).gluingData.glue (joins α β γ)).mate x ≠ x ↔ x ∈ Set.range (outer α β γ) := by
  rw [(joins_ready g f).result_active, and_iff_left ((f.sum g).full x), outer_range]

def comp : IntervalBordism α γ where
  gluingData := IntervalGluingData.extract _ _ (joins_ready g f).result_valid (remaining g f)
  valid := IntervalGluingData.valid_extract _ _ _ _
  full := IntervalGluingData.full_extract _ _ _ _

/-- Composition retains all circle data. Extending by just the two copies
of the glued boundary recovers the entire partially active diagram. -/
theorem comp_pad :
    (comp g f).gluingData.pad (outer α β γ) = (f.gluingData.sum g.gluingData).glue (joins α β γ) :=
  IntervalGluingData.pad_extract _ _ (joins_ready g f).result_valid (remaining g f)

end IntervalDiagram

end Wormholes.PinPair
