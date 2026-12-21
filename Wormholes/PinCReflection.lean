module

public import Wormholes.PinPlusFrameSign
public import Wormholes.PinCProjection

/-!
# Transport of a Clifford reflection through the shared quotient

The action on a Clifford vector is twisted by the determinant of the
frame. The circle coordinate of a change of chart contributes no sign.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC

open CliffordAlgebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Nontrivial V]

local notation "π₊" => pinProjection V

open Submodule

theorem lift_opposite (v : V) (hv : ‖v‖ = 1) (hv' : ‖-v‖ = 1) :
    incl V (reflectionLift (-v) hv') = deck V * incl V (reflectionLift v hv) := by
  rw [deck, ← map_mul]
  apply congrArg (incl V)
  apply Subtype.ext
  rw [pinDeck_mul]
  exact map_neg (ι (form V)) v

theorem lift_square (v : V) (hv : ‖v‖ = 1) :
    incl V (reflectionLift v hv) * incl V (reflectionLift v hv) = 1 := by
  rw [← map_mul, reflectionLift_sq, map_one]

variable [FiniteDimensional ℝ V]

theorem project_lift (v : V) (hv : ‖v‖ = 1) :
    project V (incl V (reflectionLift v hv)) = ((ℝ ∙ v)ᗮ.reflection, 1) :=
  Prod.ext (pinProjection_reflection v hv) (determinantCharacter_incl _)

theorem lift_change (x : pinC V) (v w : V) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (h : w = LinearMap.det (frame V x).toLinearMap • frame V x v) :
    x * incl V (reflectionLift v hv) = incl V (reflectionLift w hw) * x := by
  obtain ⟨⟨p, z⟩, rfl⟩ := mk_surjective x
  rw [frame_mk] at h
  have hp : p * reflectionLift v hv = reflectionLift w hw * p := by
    apply Subtype.ext
    change p.val * ι (form V) v = ι (form V) w * p.val
    have hf := frame_normal p ((π₊ p) v)
    rw [LinearIsometryEquiv.symm_apply_apply] at hf
    rw [h, map_smul, smul_mul_assoc]
    exact hf
  rw [mk_factor]
  change incl V p * phase V z * _ = _ * (incl V p * phase V z)
  rw [mul_assoc, phase_central, ← mul_assoc, ← map_mul, hp, map_mul, mul_assoc]

theorem continuous_lift :
    Continuous (fun v : {w : V // ‖w‖ = 1} => incl V (reflectionLift v.val v.property)) :=
  continuous_incl.comp (continuous_reflectionLift V)

end Wormholes.PinPlus.PinC
