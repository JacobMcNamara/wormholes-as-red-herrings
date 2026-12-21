module

public import Wormholes.PinPlusCovering
public import Wormholes.PinPlusSmoothLift

/-!
# A lifted hyperplane reflection in the coordinates of an orthonormal frame

A frame expresses the given normal in its own coordinates. After the
reflection those coordinates change sign for the same geometric normal.
Reversing the normal for the second reflection cancels this sign.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus

open CliffordAlgebra Submodule

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (g : pinPlus V) (n : V) (hn : ‖n‖ = 1)

local notation "π₊" => pinProjection V

/-- Lift the unit normal expressed in the frame of the given Pin element. -/
def normalLiftInFrame : pinPlus V :=
  reflectionLift ((π₊ g).symm n) (by rw [LinearIsometryEquiv.norm_map, hn])

theorem normalLiftInFrame_projection :
    π₊ (g * normalLiftInFrame g n hn) = (ℝ ∙ n)ᗮ.reflection * π₊ g := by
  rw [map_mul, normalLiftInFrame, pinProjection_reflection]
  apply LinearIsometryEquiv.ext
  intro v
  have hu : ‖(π₊ g).symm n‖ = 1 := ((π₊ g).symm.norm_map n).trans hn
  have hi := (π₊ g).symm.inner_map_map n ((π₊ g) v)
  rw [LinearIsometryEquiv.symm_apply_apply] at hi
  change π₊ g ((ℝ ∙ (π₊ g).symm n)ᗮ.reflection v) = (ℝ ∙ n)ᗮ.reflection (π₊ g v)
  rw [hyperplane_apply _ hu, hyperplane_apply _ hn, map_sub, map_smul, hi,
    LinearIsometryEquiv.apply_symm_apply]

theorem normalLiftInFrame_sq : normalLiftInFrame g n hn * normalLiftInFrame g n hn = 1 :=
  reflectionLift_sq _ _

theorem normalLiftInFrame_opposite :
    normalLiftInFrame (g * normalLiftInFrame g n hn) (-n) ((norm_neg n).trans hn) = normalLiftInFrame g n hn := by
  have hu : (π₊ (g * normalLiftInFrame g n hn)).symm (-n) = (π₊ g).symm n := by
    apply (π₊ (g * normalLiftInFrame g n hn)).injective
    rw [LinearIsometryEquiv.apply_symm_apply, normalLiftInFrame_projection]
    change -n = (ℝ ∙ n)ᗮ.reflection (π₊ g ((π₊ g).symm n))
    rw [LinearIsometryEquiv.apply_symm_apply, reflection_orthogonalComplement_singleton_eq_neg]
  exact Subtype.ext (congrArg (ι (form V)) hu)

theorem normalLiftInFrame_reverse :
    g * normalLiftInFrame g n hn * normalLiftInFrame (g * normalLiftInFrame g n hn) (-n) ((norm_neg n).trans hn) = g := by
  rw [normalLiftInFrame_opposite, mul_assoc, normalLiftInFrame_sq, mul_one]

theorem normalLiftInFrame_neg [Nontrivial V] :
    normalLiftInFrame g (-n) ((norm_neg n).trans hn) = normalLiftInFrame g n hn * pinDeck V := by
  rw [← pinDeck_central]
  apply Subtype.ext
  rw [pinDeck_mul]
  change ι (form V) ((π₊ g).symm (-n)) = -ι (form V) ((π₊ g).symm n)
  rw [map_neg, map_neg]

theorem normalLiftInFrame_repeat [Nontrivial V] :
    g * normalLiftInFrame g n hn * normalLiftInFrame (g * normalLiftInFrame g n hn) n hn = g * pinDeck V := by
  have h := normalLiftInFrame_reverse g n hn
  rw [normalLiftInFrame_neg, ← mul_assoc] at h
  have he := congrArg (fun z => z * pinDeck V) h
  rwa [mul_assoc _ (pinDeck V), pinDeck_square, mul_one] at he

end Wormholes.PinPlus
