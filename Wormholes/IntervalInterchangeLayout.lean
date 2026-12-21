module

public import Wormholes.IntervalTensor
public import Wormholes.IntervalTriple
public import Wormholes.IntervalEndpointGluingTransport

/-!
# Endpoint layout for tensor interchange

The two independent composition spaces are regrouped into the
composition space of the two tensor products. This permutation carries
both seam families to the combined middle boundary.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalDiagram.Interchange
open SignModel
open scoped Classical

/-- Ambient endpoints of the two separate compositions. -/
abbrev Space (α β γ δ ε ζ : Type*) :=
  ((α ⊕ β) ⊕ (β ⊕ γ)) ⊕ ((δ ⊕ ε) ⊕ (ε ⊕ ζ))

/-- Ambient endpoints of the composition of the tensor products. -/
abbrev Target (α β γ δ ε ζ : Type*) :=
  ((α ⊕ δ) ⊕ (β ⊕ ε)) ⊕ ((β ⊕ ε) ⊕ (γ ⊕ ζ))

/-- First group the two inputs and two outputs, then group their boundaries. -/
def shuffle (α β γ δ ε ζ : Type*) :
    Signed (Space α β γ δ ε ζ) (Target α β γ δ ε ζ) :=
  Signed.comp
    (Signed.pair (Signed.withPositiveSigns (Equiv.sumSumSumComm α β δ ε))
      (Signed.withPositiveSigns (Equiv.sumSumSumComm β γ ε ζ)))
    (Signed.withPositiveSigns (Equiv.sumSumSumComm (α ⊕ β) (β ⊕ γ) (δ ⊕ ε) (ε ⊕ ζ)))

/-- Outer endpoints before regrouping the two compositions. -/
def outer (α β γ δ ε ζ : Type*) :
    ((α ⊕ γ) ⊕ (δ ⊕ ζ)) ↪ Space α β γ δ ε ζ :=
  Function.Embedding.sumMap (IntervalDiagram.outer α β γ) (IntervalDiagram.outer δ ε ζ)

/-- The seams belonging to the first independent composition. -/
def first (α β γ δ ε ζ : Type*) [Finite β] : Finset (SignedEndpointPair (Space α β γ δ ε ζ)) :=
  (IntervalDiagram.joins α β γ).image (SignedEndpointPair.inl ((δ ⊕ ε) ⊕ (ε ⊕ ζ)))

/-- The seams belonging to the second independent composition. -/
def second (α β γ δ ε ζ : Type*) [Finite ε] : Finset (SignedEndpointPair (Space α β γ δ ε ζ)) :=
  (IntervalDiagram.joins δ ε ζ).image (SignedEndpointPair.inr ((α ⊕ β) ⊕ (β ⊕ γ)))

/-- The regrouping introduces no endpoint signs. -/
@[simp] theorem shuffle_weight (α β γ δ ε ζ : Type*) (x : Space α β γ δ ε ζ) :
    (shuffle α β γ δ ε ζ).weight x = 1 := by
  rcases x with ((x | x) | (x | x)) | ((x | x) | (x | x)) <;>
    simp [shuffle, Signed.comp, Signed.pair, Signed.withPositiveSigns]

/-- Regrouping commutes with the inclusion of the surviving endpoints. -/
theorem outer_natural (α β γ δ ε ζ : Type*) (x : (α ⊕ γ) ⊕ (δ ⊕ ζ)) :
    (shuffle α β γ δ ε ζ).pointEquiv (outer α β γ δ ε ζ x) =
      IntervalDiagram.outer (α ⊕ δ) (β ⊕ ε) (γ ⊕ ζ)
        ((Signed.withPositiveSigns (Equiv.sumSumSumComm α γ δ ζ)).pointEquiv x) := by
  rcases x with (x | x) | (x | x) <;> rfl

/-- A seam from the first composition becomes a seam of the left middle summand. -/
theorem transport_first_middle (α β γ δ ε ζ : Type*) (b : β) :
    ((IntervalDiagram.middle α γ b).inl ((δ ⊕ ε) ⊕ (ε ⊕ ζ))).transport
        (shuffle α β γ δ ε ζ) =
      IntervalDiagram.middle (α ⊕ δ) (γ ⊕ ζ) (Sum.inl b : β ⊕ ε) := by
  apply SignedEndpointPair.ext
  · rfl
  · rfl
  · simp [SignedEndpointPair.transport_gluingSign, IntervalDiagram.middle]

/-- A seam from the second composition becomes a seam of the right middle summand. -/
theorem transport_second_middle (α β γ δ ε ζ : Type*) (e : ε) :
    ((IntervalDiagram.middle δ ζ e).inr ((α ⊕ β) ⊕ (β ⊕ γ))).transport
        (shuffle α β γ δ ε ζ) =
      IntervalDiagram.middle (α ⊕ δ) (γ ⊕ ζ) (Sum.inr e : β ⊕ ε) := by
  apply SignedEndpointPair.ext
  · rfl
  · rfl
  · simp [SignedEndpointPair.transport_gluingSign, IntervalDiagram.middle]

/-- The two separate seam sets become precisely all the combined middle seams. -/
theorem joins_image (α β γ δ ε ζ : Type*) [Finite β] [Finite ε] :
    (first α β γ δ ε ζ ∪ second α β γ δ ε ζ).image
        (fun s => s.transport (shuffle α β γ δ ε ζ)) =
      IntervalDiagram.joins (α ⊕ δ) (β ⊕ ε) (γ ⊕ ζ) := by
  rw [Finset.image_union]
  simp only [first, second, IntervalDiagram.joins, Finset.image_image, Function.comp_def,
    transport_first_middle, transport_second_middle]
  ext s
  simp only [Finset.mem_union, Finset.mem_image, IntervalDiagram.mem_points, true_and]
  constructor
  · rintro (⟨b, hb⟩ | ⟨e, he⟩)
    · exact ⟨Sum.inl b, hb⟩
    · exact ⟨Sum.inr e, he⟩
  · rintro ⟨b | e, h⟩
    · exact Or.inl ⟨b, h⟩
    · exact Or.inr ⟨e, h⟩

end Wormholes.PinPair.IntervalDiagram.Interchange
