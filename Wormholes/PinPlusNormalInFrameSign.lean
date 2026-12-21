module

public import Wormholes.PinPlusNormalInFrame
public import Wormholes.PinPlusFrameSign

/-!
# Right change of frame for the lifted normal reflection

The normal in the frame g k is obtained by applying the inverse
projection of k to the normal in the frame g. Moving this Clifford
vector across k contributes the determinant of its projection.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus

open CliffordAlgebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (g k : pinPlus V) (n : V) (hn : ‖n‖ = 1)

local notation "π₊" => pinProjection V
local notation "i" => ι (form V)

private theorem normalLiftSign_val :
    (g * k * normalLiftInFrame (g * k) n hn).val =
      LinearMap.det (π₊ k).toLinearMap • (g * normalLiftInFrame g n hn * k).val := by
  change g.val * k.val * i ((π₊ (g * k)).symm n) =
    LinearMap.det (π₊ k).toLinearMap • (g.val * i ((π₊ g).symm n) * k.val)
  rw [map_mul, mul_assoc, mul_assoc]
  change g.val * (k.val * i ((π₊ k).symm ((π₊ g).symm n))) = _
  rw [frame_normal, mul_smul_comm]

theorem normalLiftSign_pos (hk : LinearMap.det (π₊ k).toLinearMap = 1) :
    g * k * normalLiftInFrame (g * k) n hn = g * normalLiftInFrame g n hn * k := by
  apply Subtype.ext
  rw [normalLiftSign_val, hk, one_smul]

theorem normalLiftSign_neg [Nontrivial V] (hk : LinearMap.det (π₊ k).toLinearMap = -1) :
    g * k * normalLiftInFrame (g * k) n hn = g * normalLiftInFrame g n hn * k * pinDeck V := by
  rw [← pinDeck_central]
  apply Subtype.ext
  rw [normalLiftSign_val, hk, neg_one_smul, pinDeck_mul]

end Wormholes.PinPlus
