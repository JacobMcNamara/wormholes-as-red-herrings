module

public import Wormholes.IntervalComposition
public import Wormholes.IntervalEmbeddingSew
public import Wormholes.IntervalSuccessive

/-!
# A common space for both bracketings of three interval diagrams
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open scoped Classical
variable {α β : Type*}

open SignModel
variable {γ δ : Type*}

namespace IntervalDiagram
open Function.Embedding

theorem joins_ready_gluingData [Finite β] (g : IntervalBordism β γ) (f : IntervalBordism α β) :
    (f.gluingData.sum g.gluingData).Ready (joins α β γ) := joins_ready g f

theorem comp_pad_into [Finite β] (g : IntervalBordism β γ) (f : IntervalBordism α β)
    (i : ((α ⊕ β) ⊕ (β ⊕ γ)) ↪ δ) :
    (comp g f).gluingData.pad ((outer α β γ).trans i) =
      ((f.gluingData.sum g.gluingData).pad i).glue ((joins α β γ).image fun s => s.map i) := by
  rw [← IntervalGluingData.pad_comp, comp_pad, IntervalGluingData.pad_glue _ _ _ (joins_ready_gluingData g f)]

namespace Triple

/-- Keep both copies of each intermediate boundary in a fixed order. -/
abbrev Space (α β γ δ : Type*) := (α ⊕ β) ⊕ ((β ⊕ γ) ⊕ (γ ⊕ δ))

def left (α β γ δ : Type*) : ((α ⊕ γ) ⊕ (γ ⊕ δ)) ↪ Space α β γ δ :=
  (sumMap (outer α β γ) (Function.Embedding.refl (γ ⊕ δ))).trans (Equiv.sumAssoc _ _ _).toEmbedding

def right (α β γ δ : Type*) : ((α ⊕ β) ⊕ (β ⊕ δ)) ↪ Space α β γ δ :=
  sumMap (Function.Embedding.refl (α ⊕ β)) (outer β γ δ)

theorem outer_eq (α β γ δ : Type*) :
    (outer α γ δ).trans (left α β γ δ) = (outer α β δ).trans (right α β γ δ) := by
  ext x
  cases x <;> rfl

def first (α β γ δ : Type*) [Finite β] : Finset (SignedEndpointPair (Space α β γ δ)) :=
  (joins α β δ).image fun s => s.map (right α β γ δ)

def second (α β γ δ : Type*) [Finite γ] : Finset (SignedEndpointPair (Space α β γ δ)) :=
  (joins α γ δ).image fun s => s.map (left α β γ δ)

theorem second_eq (α β γ δ : Type*) [Finite γ] :
    second α β γ δ = (joins β γ δ).image (SignedEndpointPair.inr (α ⊕ β)) := by
  simp only [second, joins, Finset.image_image]
  rfl

theorem first_eq (α β γ δ : Type*) [Finite β] :
    first α β γ δ =
      ((joins α β γ).image (SignedEndpointPair.inl (γ ⊕ δ))).image
        (fun s => s.transport (Signed.assoc (α ⊕ β) (β ⊕ γ) (γ ⊕ δ))) := by
  simp only [first, joins, Finset.image_image]
  rfl

end Triple

end IntervalDiagram

end Wormholes.PinPair
