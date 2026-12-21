module

public import Wormholes.PinCProjection

/-!
# A 2π rotation of the complex determinant line

The projected path fixes the frame and rotates the line through angle t.
The lift starting at the identity reaches the central deck element at 2π.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Nontrivial V]

def phaseLift (t : ℝ) : pinC V := phase V (Circle.exp (t / 2))

variable {V}

theorem phaseLift_zero : phaseLift V 0 = 1 := by
  rw [phaseLift, zero_div, Circle.exp_zero, map_one]

theorem phaseLift_add (s t : ℝ) : phaseLift V (s + t) = phaseLift V s * phaseLift V t := by
  rw [phaseLift, add_div, Circle.exp_add, map_mul]
  rfl

theorem phaseLift_full : phaseLift V (2 * Real.pi) = deck V := by
  rw [phaseLift, show 2 * Real.pi / 2 = Real.pi by ring, deck_phase]
  apply congrArg (phase V)
  exact Circle.ext (by rw [Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_neg, Circle.coe_one])

theorem phaseLift_add_full (t : ℝ) :
    phaseLift V (t + 2 * Real.pi) = phaseLift V t * deck V := by
  rw [phaseLift_add, phaseLift_full]

variable [FiniteDimensional ℝ V]

theorem continuous_phaseLift : Continuous (phaseLift V) :=
  continuous_phase.comp (Circle.exp.continuous.comp (continuous_id.div_const 2))

theorem project_phaseLift (t : ℝ) : project V (phaseLift V t) = (1, Circle.exp t) := by
  refine Prod.ext (frame_phase _) ?_
  change determinantCharacter V (phase V (Circle.exp (t / 2))) = Circle.exp t
  rw [determinantCharacter_phase, sq, ← Circle.exp_add, add_halves]

theorem phaseLift_unique (f : ℝ → pinC V) (hf : Continuous f) (h0 : f 0 = 1)
    (hp : ∀ t, project V (f t) = (1, Circle.exp t)) : f = phaseLift V :=
  project_covering.eq_of_comp_eq hf continuous_phaseLift
    (funext fun t => (hp t).trans (project_phaseLift t).symm) 0
    (h0.trans phaseLift_zero.symm)

end Wormholes.PinPlus.PinC
