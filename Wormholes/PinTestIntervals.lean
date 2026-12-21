module

public import Wormholes.PinPositive
public import Wormholes.PinPointCover

/-!
# Single-interval overlap, relabeling, and the three-strand test
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open PinPoint
namespace Test

/-- Fix a point and use the other presentation of its gauge for the
conjugate. Both have the same positive normal. -/
def positivePoint : Point := ⟨false, false⟩

def ends : Boundary := .even 1 (fun i => if i.2 then bar positivePoint else positivePoint)

def pair (s : ℤˣ) : Pairing (Fin 1) where
  order := 1
  weight k := if k.2 then -s else s
  reverse _ := rfl

def cup (s : ℤˣ) : ends.Filling := (1, pair s)

theorem phase (s : ℤˣ) : (pair s).phase = (s : ℤ) := by
  simp [Pairing.phase, Pairing.value, pair]

theorem gram (s t : ℤˣ) :
    partition.ζ (ends.overlap (cup s) (cup t)) = (s : ℤ) * (t : ℤ) := by
  change ((ends.overlap (cup s) (cup t)).partitionSign : ℂ) = _
  rw [ends.factor]
  change ((Circles.partitionSign 1 * (pair s).phase * (Circles.partitionSign 1 * (pair t).phase) : ℤ) : ℂ) = _
  simp [phase]

/-- Parallel transport from the first outward end to the second.
For the positive cup this is the Hermitian structure on the ket bordism of the identity. -/
def intervalTransport (s : ℤˣ) := liftSign positivePoint (bar positivePoint) s

theorem ketBordism_id : intervalTransport 1 = rhoLabel positivePoint := by
  simp [intervalTransport, liftSign, positivePoint, axis, rhoLabel, PinPoint.gauge, normal, bar, sign]

theorem twist_first (s : ℤˣ) : intervalTransport s * (twist positivePoint).label⁻¹ = intervalTransport (-s) := by
  simp [intervalTransport, liftSign, neg_div]

theorem twist_second (s : ℤˣ) : (twist (bar positivePoint)).label * intervalTransport s = intervalTransport
    (-s) := by
  simp [intervalTransport, liftSign, neg_div]

open scoped ComplexConjugate

/-- The cap has the same endpoint order as the cup. -/
def cap : ℂ := (rhoLabel (bar positivePoint))⁻¹ * (gauge positivePoint * gauge (bar positivePoint)) *
  conj (intervalTransport 1) * rhoLabel positivePoint

theorem cap_label : cap = -intervalTransport 1 :=
  interval_dagger _ _ _ (liftSign_sq _ _ _)

/-- Trace the single open strand through the insertion, the outer
exchange with a middle twist, and the adjoint insertion. In order it
uses the identity, first-to-second cap, and second-to-third cup. -/
def pathLabel : ℂ :=
  ((twist (bar positivePoint)).label * intervalTransport 1)⁻¹ * cap * (ident positivePoint).label

theorem pathLabel_one : pathLabel = 1 := by
  have h : intervalTransport 1 ≠ 0 := by rw [ketBordism_id]; simp [rhoLabel, positivePoint, normal, PinPoint.gauge, sign]
  rw [pathLabel, cap_label, twist_label, ident_label, neg_one_mul,
    inv_mul_cancel₀ (neg_ne_zero.mpr h), one_mul]

def path : Iso positivePoint positivePoint := ⟨pathLabel, by rw [pathLabel_one, one_pow, normal_mul_self]⟩

theorem path_identity : path = ident positivePoint := by ext; exact pathLabel_one

theorem reflection_square : comp (barIso (PinPoint.reflection positivePoint)) (PinPoint.reflection positivePoint) =
    twist positivePoint := by
  ext
  exact congrArg Iso.label (bar_reflection_comp_reflection positivePoint)

end Test
end Wormholes.PinPair
