module

public import Wormholes.IntervalTrace
public import Wormholes.IntervalTensor
public import Wormholes.IntervalInterchangeRaw

/-!
# Multiplicativity of closure under tensor product
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalDiagram

open SignModel
open scoped Classical

variable {α β : Type*}

@[simp] theorem loop_inl_transport (c : ℤˣ) (x : α) :
    ((loop c x).inl (β ⊕ β)).transport
      (Signed.withPositiveSigns (Equiv.sumSumSumComm α α β β)) = loop c (.inl x : α ⊕ β) := by
  apply SignedEndpointPair.ext <;>
    simp [loop, SignedEndpointPair.inl, SignedEndpointPair.transport, Signed.withPositiveSigns, Equiv.sumSumSumComm]

@[simp] theorem loop_inr_transport (c : ℤˣ) (x : β) :
    ((loop c x).inr (α ⊕ α)).transport
      (Signed.withPositiveSigns (Equiv.sumSumSumComm α α β β)) = loop c (.inr x : α ⊕ β) := by
  apply SignedEndpointPair.ext <;>
    simp [loop, SignedEndpointPair.inr, SignedEndpointPair.transport, Signed.withPositiveSigns, Equiv.sumSumSumComm]

/-- Tensor's boundary relabeling carries the two separate closing families
to the closing family of the tensor. -/
theorem loops_pair [Finite α] [Finite β] (c : ℤˣ) :
    (((loops α c).image (SignedEndpointPair.inl (β ⊕ β)) ∪
      (loops β c).image (SignedEndpointPair.inr (α ⊕ α))).image fun s =>
      s.transport (Signed.withPositiveSigns (Equiv.sumSumSumComm α α β β))) = loops (α ⊕ β) c := by
  simp only [loops, Finset.image_union, Finset.image_image, Function.comp_def,
    loop_inl_transport, loop_inr_transport]
  ext s
  simp only [Finset.mem_union, Finset.mem_image, mem_points, true_and]
  constructor
  · rintro (⟨x,hx⟩ | ⟨x,hx⟩)
    · exact ⟨.inl x,hx⟩
    · exact ⟨.inr x,hx⟩
  · rintro ⟨x,hx⟩
    cases x with
    | inl x => exact Or.inl ⟨x,hx⟩
    | inr x => exact Or.inr ⟨x,hx⟩

/-- Closing a tensor product multiplies its complete signed circle data. -/
theorem trace_pair [Finite α] [Finite β] (c : ℤˣ) (f : IntervalBordism α α) (g : IntervalBordism β β) :
    trace c (pair f g) = trace c f * trace c g := by
  have hp := loops_ready c f
  have hq := loops_ready c g
  have ht := IntervalGluingData.transport_glue (f.gluingData.sum g.gluingData)
    ((loops α c).image (SignedEndpointPair.inl (β ⊕ β)) ∪
      (loops β c).image (SignedEndpointPair.inr (α ⊕ α)))
    (Signed.withPositiveSigns (Equiv.sumSumSumComm α α β β)) (IntervalGluingData.Ready.sum hp hq)
  rw [loops_pair] at ht
  have hc := congrArg (fun w : IntervalGluingData ((α ⊕ β) ⊕ (α ⊕ β)) => w.closed) ht
  rw [IntervalGluingData.transport_closed, IntervalGluingData.glue_sum _ _ _ _ hp hq] at hc
  exact hc.symm

end Wormholes.PinPair.IntervalDiagram
