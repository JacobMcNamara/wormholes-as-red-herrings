module

public import Wormholes.IntervalClosureLayout
public import Wormholes.IntervalCyclic

/-!
# Ordinary cross-joining of interval diagrams

The input exchange after tensoring carries the composition and final
closing seams to the ordinary closing seams of the tensor product.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalDiagram
open SignModel
open scoped Classical
variable {α : Type*}

/-- The cross-closing endpoint permutation acts on the tensor's input block. -/
theorem CrossClosure.gluingData_shuffle (f g : IntervalBordism α α) :
    (f.gluingData.sum g.gluingData).transport (CrossClosure.shuffle α) =
      ((pair f g).transport (Signed.pair (Signed.swap α α) (Signed.ident (α ⊕ α)))).gluingData := by
  rw [CrossClosure.shuffle, IntervalGluingData.transport_comp]
  rfl

/-- Ordinary input exchange joins the two closures into the closure of the composite. -/
theorem trace_cross_joining [Finite α] (f g : IntervalBordism α α) :
    trace 1 ((pair f g).transport
      (Signed.pair (Signed.swap α α) (Signed.ident (α ⊕ α)))) = trace 1 (comp f g) := by
  have hr := (joins_ready_gluingData g f).union (last_ready 1 g f)
  have ht := IntervalGluingData.transport_glue (f.gluingData.sum g.gluingData)
    (joins α α α ∪ lastJoins α α 1) (CrossClosure.shuffle α) hr
  rw [CrossClosure.seams_image] at ht
  have hc := congrArg IntervalGluingData.closed ht
  rw [IntervalGluingData.transport_closed, CrossClosure.gluingData_shuffle] at hc
  calc
    _ = ((f.gluingData.sum g.gluingData).glue (joins α α α ∪ lastJoins α α 1)).closed := hc.symm
    _ = trace 1 (comp g f) := (trace_comp 1 g f).symm
    _ = trace 1 (comp f g) := cyclic 1 f g

end Wormholes.PinPair.IntervalDiagram
