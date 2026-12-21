module

public import Wormholes.IntervalTraceTensor

/-!
# Regrouping the seams of a crossed interval closure

The composition seams and the last closing seams become the two
summands of the complete loop family after exchanging the appropriate
endpoint blocks. No endpoint signs are introduced by this permutation.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalDiagram.CrossClosure
open SignModel
open scoped Classical

/-- Regroup the four endpoints and exchange the two new incoming blocks. -/
def shuffle (α : Type*) : Signed ((α ⊕ α) ⊕ (α ⊕ α)) ((α ⊕ α) ⊕ (α ⊕ α)) :=
  Signed.comp (Signed.pair (Signed.swap α α) (Signed.ident (α ⊕ α)))
    (Signed.withPositiveSigns (Equiv.sumSumSumComm α α α α))

/-- The endpoint shuffle has unit signs. -/
@[simp] theorem shuffle_weight (α : Type*) (x : (α ⊕ α) ⊕ (α ⊕ α)) :
    (shuffle α).weight x = 1 := by
  rcases x with (x | x) | (x | x) <;>
    simp [shuffle, Signed.comp, Signed.pair, Signed.swap, Signed.ident, Signed.withPositiveSigns]

/-- A composition seam becomes the loop on the first new boundary summand. -/
@[simp] theorem shuffle_middle (α : Type*) (x : α) :
    (IntervalDiagram.middle α α x).transport (shuffle α) =
      IntervalDiagram.loop (1 : ℤˣ) (Sum.inl x : α ⊕ α) := by
  apply SignedEndpointPair.ext
  · rfl
  · rfl
  · simp [SignedEndpointPair.transport_gluingSign, IntervalDiagram.middle, IntervalDiagram.loop]

/-- The final closing seam becomes the loop on the second boundary summand. -/
@[simp] theorem shuffle_last (α : Type*) (x : α) :
    ((IntervalDiagram.loop (1 : ℤˣ) x).map (IntervalDiagram.outer α α α)).transport (shuffle α) =
      IntervalDiagram.loop (1 : ℤˣ) (Sum.inr x : α ⊕ α) := by
  apply SignedEndpointPair.ext
  · rfl
  · rfl
  · simp [SignedEndpointPair.transport_gluingSign, IntervalDiagram.loop]

/-- All composition and final closure seams become the complete loop family. -/
theorem seams_image (α : Type*) [Finite α] :
    (IntervalDiagram.joins α α α ∪ IntervalDiagram.lastJoins α α (1 : ℤˣ)).image
        (fun s => s.transport (shuffle α)) = IntervalDiagram.loops (α ⊕ α) 1 := by
  simp only [IntervalDiagram.joins, IntervalDiagram.lastJoins, IntervalDiagram.loops,
    Finset.image_union, Finset.image_image, Function.comp_def, shuffle_middle, shuffle_last]
  ext s
  simp only [Finset.mem_union, Finset.mem_image, IntervalDiagram.mem_points, true_and]
  constructor
  · rintro (⟨x, hx⟩ | ⟨x, hx⟩)
    · exact ⟨Sum.inl x, hx⟩
    · exact ⟨Sum.inr x, hx⟩
  · rintro ⟨x | x, hx⟩
    · exact Or.inl ⟨x, hx⟩
    · exact Or.inr ⟨x, hx⟩

end Wormholes.PinPair.IntervalDiagram.CrossClosure
