module

public import Wormholes.PinPlusPlaneAction
public import Wormholes.PinPlusRotationLift
public import Wormholes.PinPlusFrameSign

/-!
# The lifted one-parameter rotation group

The angle law follows by uniqueness of lifts. A shift by one full
rotation by 2π multiplies the lift by the deck element. Two such rotations cancel.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus

open CliffordAlgebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (v w : V) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : inner ℝ v w = 0)

variable [FiniteDimensional ℝ V] [Nontrivial V]

local notation "rotationLift" => rotationLift v w hv hw hvw

theorem rotationLift_add (s t : ℝ) : rotationLift (s + t) = rotationLift s * rotationLift t := by
  have h := continuous_rotationLift v w hv hw hvw
  have he : (fun a : ℝ => rotationLift (s + a)) = (fun a : ℝ => rotationLift s * rotationLift a) := by
    apply pinProjection_covering.eq_of_comp_eq
      (h.comp (continuous_const.add continuous_id)) (continuous_const.mul h) _ 0
    · change rotationLift (s + 0) = rotationLift s * rotationLift 0
      rw [add_zero, rotationLift_zero, mul_one]
    · funext x
      change pinProjection V (rotationLift (s + x)) = pinProjection V (rotationLift s * rotationLift x)
      rw [map_mul, rotationLift_projects, rotationLift_projects, rotationLift_projects, planeRotation_add v w hv hw hvw]
  exact congrFun he t

theorem rotationLift_add_full (t : ℝ) :
    rotationLift (t + 2 * Real.pi) = rotationLift t * pinDeck V := by
  rw [rotationLift_add, rotationLift_full]

theorem rotationLift_add_double (t : ℝ) :
    rotationLift (t + 4 * Real.pi) = rotationLift t := by
  rw [show t + 4 * Real.pi = t + 2 * Real.pi + 2 * Real.pi by ring,
    rotationLift_add_full, rotationLift_add_full, mul_assoc, pinDeck_square, mul_one]

omit [Nontrivial V] in
theorem rotationLift_det (t : ℝ) :
    LinearMap.det (pinProjection V (rotationLift t)).toLinearMap = 1 := by
  rw [rotationLift_projects, planeRotation_det v w hv hw hvw]

end Wormholes.PinPlus
