module

public import Wormholes.IntervalAction
public import Wormholes.IntervalClosureTrace
public import Wormholes.GeometricTrace

/-!
# Super-trace and ordinary trace for signed intervals

Gluing the endpoints directly uses the sign +1. It gives the
super-trace (3.27). Inserting θ before gluing changes the sign
to −1 and gives the ordinary trace (3.28).
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalModel
open SignModel IntervalDiagram TracePairingData
open scoped Classical

/-- Untwisted geometric closure of a signed interval diagram. -/
def closure : ops.Supertrace where
  str {A} f := IntervalDiagram.trace 1 f
  trace_eq_supertrace_twist := by
    intro A f
    change IntervalDiagram.trace (-1) f = IntervalDiagram.trace 1 (IntervalDiagram.post (Signed.twist A.pt) f)
    simpa only [neg_neg] using (IntervalDiagram.trace_twist (-1) f).symm

/-- Ordinary cross-joining retains precisely the closure of the composite. -/
theorem cross_joining : closure.CrossJoining := by
  intro A f g
  change IntervalDiagram.trace 1 (ops.pre (ops.swap A A) (IntervalDiagram.pair f g)) =
    IntervalDiagram.trace 1 (IntervalDiagram.comp f g)
  erw [pre_eq]
  exact IntervalDiagram.trace_cross_joining f g

end Wormholes.PinPair.IntervalModel
