module

public import Mathlib.Data.Prod.Basic

/-! # The map of a family restricted to one parameter -/

@[expose] public section

namespace Wormholes.SmoothOne

/-- Restrict a map into a product to the fiber of its first coordinate. -/
def slice {E T M : Type*} (p : E → T × M) (t : T) :
    {z : E // (p z).1 = t} → M := fun z => (p z.val).2

end Wormholes.SmoothOne
