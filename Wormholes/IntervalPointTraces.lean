module

public import Wormholes.IntervalCylinderTensor
public import Wormholes.IntervalEndpointGluingTransport

/-!
# Closing the interval at a single point (6.21)

The ordinary trace has the anti-periodic spin structure and gives
ζ(S¹_ap) = +1. The super-trace has the periodic spin structure and
gives ζ(S¹_p) = −1.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open scoped Classical
variable {α β : Type*}

open SignModel
variable {γ δ : Type*}

namespace IntervalDiagram
def post (u : Signed β γ) (f : IntervalBordism α β) : IntervalBordism α γ :=
  f.transport (Signed.pair (Signed.ident α) u)

theorem loops_twist (α : Type*) [Finite α] (c : ℤˣ) :
    (loops α c).image (fun s => s.transport (Signed.pair (Signed.ident α) (Signed.twist α))) =
      loops α (-c) := by
  simp only [loops, Finset.image_image]
  congr 1
  funext x
  apply SignedEndpointPair.ext
  · rfl
  · rfl
  · change (-1 : ℤˣ) * 1 * c = -c
    simp

theorem trace_twist [Finite α] (c : ℤˣ) (f : IntervalBordism α α) :
    trace (-c) (post (Signed.twist α) f) = trace c f := by
  unfold post trace
  rw [transport_gluingData, ← loops_twist, ← IntervalGluingData.transport_glue _ _ _ (loops_ready c f),
    IntervalGluingData.transport_closed]

theorem points_one : points (Fin 1) = {0} := by
  ext x
  simp [Subsingleton.elim x 0]

theorem trace_point (c : ℤˣ) :
    trace c (ident (Fin 1)) = Circles.single c := by
  simp [trace, loops, points_one, IntervalGluingData.sew, IntervalGluingData.extra, loop, ident]

/-- The two ways of closing one point give distinct circle classes and
opposite amplitudes. -/
theorem point_test :
    trace (-1) (ident (Fin 1)) = Circles.single (-1) ∧
    trace (-1) (post (Signed.twist (Fin 1)) (ident (Fin 1))) = Circles.single 1 ∧
    Circles.ζ (trace (-1) (ident (Fin 1))) = 1 ∧
    Circles.ζ (trace 1 (ident (Fin 1))) = -1 := by
  rw [trace_twist, trace_point, trace_point]
  exact ⟨rfl,rfl,Circles.antiperiodic,Circles.periodic⟩

end IntervalDiagram

end Wormholes.PinPair
