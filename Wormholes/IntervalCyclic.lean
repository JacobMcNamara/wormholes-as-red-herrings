module

public import Wormholes.IntervalTrace
public import Wormholes.IntervalEndpointGluingTransport

/-!
# Cyclicity of closures of signed interval bordisms

A signed block exchange carries the full seam set for either cyclic order
to the other. Its constant sign on each original diagram cancels at the
two ends of every interior interval.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalDiagram

open SignModel
open scoped Classical

variable {α β : Type*}

/-- Exchange the two interval diagrams and adjust every crossing seam by
the closure sign. -/
def cyclicSwap (α β : Type*) (c : ℤˣ) :
    Signed ((α ⊕ β) ⊕ (β ⊕ α)) ((β ⊕ α) ⊕ (α ⊕ β)) where
  pointEquiv := Equiv.sumComm _ _
  weight := Sum.elim (fun _ => c) (fun _ => 1)

/-- The constant block weights cancel on all interior intervals. -/
theorem cyclicSwap_gluingData (c : ℤˣ) (p : IntervalGluingData (α ⊕ β)) (q : IntervalGluingData (β ⊕ α)) :
    (p.sum q).transport (cyclicSwap α β c) = q.sum p := by
  apply IntervalGluingData.ext
  · funext x
    cases x <;> simp [IntervalGluingData.transport, IntervalGluingData.sum, cyclicSwap]
  · funext x
    cases x <;> simp [IntervalGluingData.transport, IntervalGluingData.sum, cyclicSwap, Int.units_mul_self]
  · exact mul_comm _ _

/-- Composition seams become closure seams under the signed block exchange. -/
theorem cyclicSwap_joins [Finite β] (c : ℤˣ) :
    (joins α β α).image (fun s => s.transport (cyclicSwap α β c)) =
      lastJoins β α c := by
  simp only [joins, lastJoins, loops, Finset.image_image]
  apply Finset.image_congr
  intro b _
  apply SignedEndpointPair.ext <;> simp [middle, loop, outer, SignedEndpointPair.map, SignedEndpointPair.transport, cyclicSwap]

/-- Closure seams become composition seams because the two closure signs cancel. -/
theorem cyclicSwap_lastJoins [Finite α] (c : ℤˣ) :
    (lastJoins α β c).image (fun s => s.transport (cyclicSwap α β c)) =
      joins β α β := by
  simp only [lastJoins, loops, joins, Finset.image_image]
  apply Finset.image_congr
  intro a _
  apply SignedEndpointPair.ext <;>
    simp [middle, loop, outer, SignedEndpointPair.map, SignedEndpointPair.transport, cyclicSwap,
      Int.units_mul_self]

/-- Closing a composite is invariant under cyclic interchange of its two factors,
for either signed closure convention. -/
theorem cyclic [Finite α] [Finite β] (c : ℤˣ) (f : IntervalBordism α β) (g : IntervalBordism β α) :
    trace c (comp g f) = trace c (comp f g) := by
  rw [trace_comp c g f, trace_comp c f g]
  have hready := (joins_ready_gluingData g f).union (last_ready c g f)
  have he := congrArg IntervalGluingData.closed
    (IntervalGluingData.transport_glue (f.gluingData.sum g.gluingData)
      (joins α β α ∪ lastJoins α β c) (cyclicSwap α β c) hready)
  simpa only [IntervalGluingData.transport_closed, cyclicSwap_gluingData, Finset.image_union,
    cyclicSwap_joins, cyclicSwap_lastJoins, Finset.union_comm] using he

end Wormholes.PinPair.IntervalDiagram
