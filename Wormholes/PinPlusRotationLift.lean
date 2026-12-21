module

public import Wormholes.PinPlusPlaneRotation
public import Wormholes.PinPlusCovering

/-!
# Lifting a plane rotation to Pin⁺

The two reflecting hyperplanes have normals differing by half the
angle. A continuous lift starting at one ends at the deck element
after a 2π rotation.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus

open CliffordAlgebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (v w : V) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : inner ℝ v w = 0)

def rotationLift (t : ℝ) : pinPlus V :=
  reflectionLift (halfAxis v w t) (halfAxis_unit v w hv hw hvw t) * reflectionLift v hv

local notation "R" => rotationLift v w hv hw hvw

theorem rotationLift_zero : R 0 = 1 := by
  have he : reflectionLift (halfAxis v w 0) (halfAxis_unit v w hv hw hvw 0) =
      reflectionLift v hv := Subtype.ext (congrArg (ι (form V)) (halfAxis_zero v w))
  rw [rotationLift, he, reflectionLift_sq]

theorem rotationLift_full [Nontrivial V] : R (2 * Real.pi) = pinDeck V := by
  have he : reflectionLift (halfAxis v w (2 * Real.pi))
      (halfAxis_unit v w hv hw hvw (2 * Real.pi)) = pinDeck V * reflectionLift v hv := by
    apply Subtype.ext
    rw [pinDeck_mul]
    change ι (form V) (halfAxis v w (2 * Real.pi)) = -ι (form V) v
    rw [halfAxis_two_pi, map_neg]
  rw [rotationLift, he, mul_assoc, reflectionLift_sq, mul_one]

variable [FiniteDimensional ℝ V]

theorem rotationLift_projects (t : ℝ) :
    pinProjection V (R t) = planeRotation v w t := by
  rw [rotationLift, map_mul, pinProjection_reflection, pinProjection_reflection]
  rfl

theorem continuous_rotationLift : Continuous (R) := by
  have ha : Continuous (fun t : ℝ => (⟨halfAxis v w t, halfAxis_unit v w hv hw hvw t⟩ :
      {x : V // ‖x‖ = 1})) := (continuous_halfAxis v w).subtype_mk _
  exact ((continuous_reflectionLift V).comp ha).mul continuous_const

variable [Nontrivial V]

theorem rotationLift_unique (f : ℝ → pinPlus V) (hf : Continuous f) (h0 : f 0 = 1)
    (hp : ∀ t, pinProjection V (f t) = planeRotation v w t) : f = R :=
  pinProjection_covering.eq_of_comp_eq hf (continuous_rotationLift v w hv hw hvw)
    (funext fun t => (hp t).trans (rotationLift_projects v w hv hw hvw t).symm) 0
    (h0.trans (rotationLift_zero v w hv hw hvw).symm)

end Wormholes.PinPlus
