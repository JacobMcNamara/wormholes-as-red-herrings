module

public import Wormholes.PinPlusPullback

/-!
# Transferring transition maps between the two groups

The lift recovered from a stabilized transition is unique. Hence it
respects identity transitions, triple overlaps and changes of frame.
The statements concern group elements at a point of the overlap.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus

open CliffordAlgebra

variable {V L : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]

local notation "C[" X "]" => CliffordAlgebra (form X)
local notation "StabilizedSpace" => Stabilized V L

variable [FiniteDimensional ℝ V]

variable (unitVector : L) (hd : ‖unitVector‖ = 1) (hL : Module.finrank ℝ L = 1)
local notation "π₊" => pinProjection V
local notation "ψ" => pinToSpin V unitVector hd

variable [Nontrivial V]

local notation "O" => V ≃ₗᵢ[ℝ] V
local notation "Spin" => spinGroup (form StabilizedSpace)
variable {f g k l : V ≃ₗᵢ[ℝ] V}
  {a b p q : spinGroup (form (Stabilized V L))}

/-- The lift recovered from an element of the pullback. -/
def recoverPin (unitVector : L) (hd : ‖unitVector‖ = 1) (hL : Module.finrank ℝ L = 1)
    (h : coversBlock f a) : pinPlus V :=
  ((pinToSpin_pullback unitVector hd hL f a).mp h).exists.choose

local notation "r" => recoverPin unitVector hd hL

theorem recoverPin_spec (h : coversBlock f a) :
    π₊ (r h) = f ∧ ψ (r h) = a :=
  ((pinToSpin_pullback unitVector hd hL f a).mp h).exists.choose_spec

theorem recoverPin_left_inv (x : pinPlus V) :
    r (coversBlock_pin unitVector hd hL x) = x :=
  pinToSpin_injective unitVector hd (recoverPin_spec unitVector hd hL _).2

theorem recoverPin_identity (h : coversBlock (1 : O) (1 : Spin)) : r h = 1 := by
  apply pinToSpin_injective unitVector hd
  rw [map_one, (recoverPin_spec unitVector hd hL h).2]

theorem recoverPin_triple (ha : coversBlock f a) (hb : coversBlock g b)
    (hp : coversBlock k p) (h : a * b = p) : r ha * r hb = r hp := by
  apply pinToSpin_injective unitVector hd
  rw [map_mul, (recoverPin_spec unitVector hd hL ha).2, (recoverPin_spec unitVector hd hL hb).2,
    (recoverPin_spec unitVector hd hL hp).2, h]

theorem recoverPin_square (ha : coversBlock f a) (hb : coversBlock g b)
    (hp : coversBlock k p) (hq : coversBlock l q) (h : a * b = p * q) :
    r ha * r hb = r hp * r hq := by
  apply pinToSpin_injective unitVector hd
  rw [map_mul, map_mul, (recoverPin_spec unitVector hd hL ha).2, (recoverPin_spec unitVector hd hL hb).2,
    (recoverPin_spec unitVector hd hL hp).2, (recoverPin_spec unitVector hd hL hq).2, h]

theorem recoverPin_reflection (n : V) (hn : ‖n‖ = 1)
    (h : coversBlock (π₊ (reflectionLift n hn)) (stabilizedFrame n unitVector hn hd).lift) :
    r h = reflectionLift n hn := by
  apply pinToSpin_injective unitVector hd
  rw [(recoverPin_spec unitVector hd hL h).2, pinToSpin_reflection]

end Wormholes.PinPlus
