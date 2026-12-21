module

public import Wormholes.IntervalTriple

/-!
# Closing a matching with either holonomy convention
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open scoped Classical
variable {α β : Type*}

open SignModel
variable {γ δ : Type*}

namespace IntervalDiagram
def loop (c : ℤˣ) (x : α) : SignedEndpointPair (α ⊕ α) := ⟨.inr x,.inl x,c⟩

def loops (α : Type*) [Finite α] (c : ℤˣ) : Finset (SignedEndpointPair (α ⊕ α)) :=
  (points α).image (loop c)

variable [Finite α] (c : ℤˣ) (f : IntervalBordism α α)

theorem loops_ready : f.gluingData.Ready (loops α c) := by
  apply ready_image
  · exact fun _ => Sum.inr_ne_inl
  · intro x y h
    simp [loop, SignedEndpointPair.Sep, SignedEndpointPair.Away, h.symm]

/-- Glue the endpoints with sign c. For c = +1 this gives the super-trace
(3.27). For c = −1 it includes the twist and gives the ordinary trace (3.28). -/
def trace : Circles := (f.gluingData.glue (loops α c)).closed

theorem trace_pad (e : (α ⊕ α) ↪ β) :
    trace c f = ((f.gluingData.pad e).glue ((loops α c).image fun s => s.map e)).closed := by
  rw [← IntervalGluingData.pad_glue _ _ _ (loops_ready c f), IntervalGluingData.pad_closed]
  rfl

variable [Finite β]

def lastJoins (α β : Type*) [Finite α] (c : ℤˣ) :
    Finset (SignedEndpointPair ((α ⊕ β) ⊕ (β ⊕ α))) :=
  (loops α c).image fun s => s.map (outer α β α)

theorem last_ready (g : IntervalBordism β α) (u : IntervalBordism α β) :
    ((u.gluingData.sum g.gluingData).glue (joins α β α)).Ready (lastJoins α β c) := by
  rw [← comp_pad]
  exact (loops_ready c (comp g u)).pad _

theorem trace_comp (g : IntervalBordism β α) (u : IntervalBordism α β) :
    trace c (comp g u) =
      ((u.gluingData.sum g.gluingData).glue (joins α β α ∪ lastJoins α β c)).closed := by
  rw [trace_pad c _ (outer α β α), comp_pad,
    IntervalGluingData.glue_union (joins_ready_gluingData g u) (last_ready c g u)]
  rfl

end IntervalDiagram

end Wormholes.PinPair
