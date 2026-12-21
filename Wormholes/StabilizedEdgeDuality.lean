module

public import Wormholes.StabilizedEdgeRelabel
public import Wormholes.StabilizedLabelLaws

/-!
# Duality, conjugation and the Hermitian structure at interval endpoints

These are the factors in the signed endpoint maps for the dual bordism,
the ket bordism (3.31) and conjugation.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open PinPoint
open scoped ComplexConjugate

def edgeDualSign (A : Point) (e : Bool) : ℤˣ := if e then dFlag A else -dFlag A

def edgeConjugationSign (A : Point) (e : Bool) : ℤˣ := -(xFlag A * edgeDualSign A e)

@[simp] theorem edgeDualSign_cast (A : Point) (e : Bool) :
    ((edgeDualSign A e : ℤ) : ℂ) = -edgeNormal A e := by
  cases e <;> simp [edgeDualSign, edgeNormal]

@[simp] theorem edgeConjugationSign_cast (A : Point) (e : Bool) :
    ((edgeConjugationSign A e : ℤ) : ℂ) = gauge A * edgeNormal A e := by
  simp [edgeConjugationSign]

@[simp] theorem axisAt_bar (A : Point) (e : Bool) : axisAt (bar A) e = axisAt A e := rfl

theorem axisAt_dual_not (A : Point) (e : Bool) :
    axisAt (dual A) (!e) = (edgeDualSign A e : ℤ) * axisAt A e := by
  rcases A with ⟨x, d⟩
  cases d <;> cases e <;> simp [axisAt, axis, dual, edgeDualSign, dFlag]

theorem edgeLabel_mul_sign (A B : Point) (e f : Bool) (c s : ℤˣ) :
    edgeLabel A B e f (c * s) = (c : ℤ) * edgeLabel A B e f s := by
  simp only [edgeLabel, Units.val_mul, Int.cast_mul]
  ring

theorem edgeLabel_dual (A B : Point) (e f : Bool) (s : ℤˣ) :
    edgeLabel (dual A) (dual B) (!e) (!f)
      (edgeDualSign A e * edgeDualSign B f * s) = edgeLabel A B e f s := by
  simp only [edgeLabel, axisAt_dual_not, Units.val_mul, Int.cast_mul]
  field_simp
  linear_combination unit_cast_sq (edgeDualSign B f)

theorem edgeLabel_conj_formula (A B : Point) (e f : Bool) (s : ℤˣ) :
    conj (edgeLabel A B e f s) =
      -(edgeNormal A e * edgeNormal B f) * edgeLabel A B e f s := by
  rw [← edgeLabel_sq A B e f s]
  have hm := mul_conj_of_fourth (edgeLabel_fourth A B e f s)
  symm
  calc
    _ = (edgeLabel A B e f s ^ 2 * edgeLabel A B e f s) *
        (edgeLabel A B e f s * conj (edgeLabel A B e f s)) := by rw [hm, mul_one]
    _ = edgeLabel A B e f s ^ 4 * conj (edgeLabel A B e f s) := by ring
    _ = _ := by rw [edgeLabel_fourth, one_mul]

theorem edgeLabel_conjugate (A B : Point) (e f : Bool) (s : ℤˣ) :
    edgeLabel (bar A) (bar B) e f (-(edgeConjugationSign A e * edgeConjugationSign B f * s)) =
      gauge A * gauge B * conj (edgeLabel A B e f s) := by
  rw [edgeLabel_neg, edgeLabel_mul_sign]
  simp only [Units.val_mul, Int.cast_mul, edgeConjugationSign_cast]
  change -((gauge A * edgeNormal A e * (gauge B * edgeNormal B f)) *
    edgeLabel A B e f s) = _
  rw [edgeLabel_conj_formula]
  ring

theorem edgeLabel_ketBordism_source (A B : Point) (f : Bool) (s : ℤˣ) :
    edgeLabel (bar A) B false f (-(xFlag A * dFlag A) * s) =
      edgeLabel A B true f s * (rho A).label⁻¹ := by
  rw [edgeLabel_mul_sign, rho_label, rhoLabel_inv]
  simp only [Units.val_neg, Int.cast_neg, Units.val_mul, Int.cast_mul, xFlag_cast, dFlag_cast]
  change -(gauge A * normal A) * edgeLabel A B false f s = _
  rw [← edgeLabel_source_input, rhoLabel]
  ring

theorem edgeLabel_ketBordism_target (A B : Point) (e : Bool) (s : ℤˣ) :
    edgeLabel A (bar B) e false (-(xFlag B * dFlag B) * s) =
      (rho B).label * edgeLabel A B e true s := by
  rw [edgeLabel_mul_sign, rho_label, edgeLabel_target_input]
  simp only [Units.val_neg, Int.cast_neg, Units.val_mul, Int.cast_mul, xFlag_cast, dFlag_cast]
  change -(gauge B * normal B) * edgeLabel A B e false s = _
  rw [rhoLabel]
  calc
    _ = (gauge B * normal B * Complex.I ^ 2) * edgeLabel A B e false s := by
      rw [Complex.I_sq]; ring
    _ = _ := by ring

end Wormholes.PinPair
