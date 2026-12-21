module

public import Wormholes.SignGeometry
public import Wormholes.SignLabelDet
public import Wormholes.BordismHermitianStructure

/-!
# Duality and Hermitian structures in the signed category
-/

@[expose] public noncomputable section

namespace Wormholes.SignModel

open TracePairingData Bordisms

def eta (A : SignedPoints) : ops.Iso A A.dual.dual := Signed.ident A.pt
def doubleConjugation (A : SignedPoints) : ops.Iso A A.bar.bar := Signed.ident A.pt
def rho (A : SignedPoints) : ops.Iso A A.bar.dual := A.rho
def inverseDualIso {A B : SignedPoints} (u : ops.Iso A B) : ops.Iso A.dual B.dual :=
  SignedPoints.flipDual (A := A) (B := B) u

@[simp] theorem det_eta (A : SignedPoints) : det (eta A) = 1 := Order.det_ident A.ord
@[simp] theorem det_doubleConjugation (A : SignedPoints) : det (doubleConjugation A) = 1 := Order.det_ident A.ord
@[simp] theorem det_rho (A : SignedPoints) : det (rho A) = A.gaugeSignProduct := A.det_rho

@[simp] theorem det_dual {A B : SignedPoints} (u : ops.Iso A B) :
    det (inverseDualIso u) = A.dualSign * B.dualSign * det u := A.det_flipDual B u

@[simp] theorem sc_dualizeInput (A B : SignedPoints) (f : sys.Hom A B) :
    sc (A.dualizeInput B f) = A.dualSign * sc f := rfl

def bordismDuality : BordismDuality ops where
  dual := SignedPoints.dual
  eta := eta
  inverseDualIso := @inverseDualIso
  dualHom := @SignedPoints.dualHom
  dualizeInput := SignedPoints.dualizeInput
  dualizeInput_post := by
    intro A B C v f
    apply sc_ext
    erw [sc_dualizeInput, sc_post, sc_post, det_pair, det_ident, mul_one, sc_dualizeInput]
    ac_rfl
  dualizeInput_pre := by
    intro A B C v f
    apply sc_ext
    erw [sc_dualizeInput, sc_pre, sc_post, det_pair, det_ident, one_mul, det_dual, sc_dualizeInput]
    symm
    calc
      _ = A.dualSign * A.dualSign * (C.dualSign * (det v * sc f)) := by ac_rfl
      _ = _ := by rw [Int.units_mul_self, one_mul]
  dualizeInput_dual := by
    intro A C f
    have h : C.cross A.dual = C.paritySign :=
      (crossing_eq (n := C.pointCount) (k := C.pointCount) (m := A.dual.pointCount)
        (l := C.pointCount) rfl f.same).trans
        (crossing_diag C.pointCount)
    apply sc_ext
    erw [sc_dualizeInput, sc_post, det_pair, det_ident, det_eta, one_mul, sc_post,
      det_swap, h, sc_dualizeInput, SignedPoints.dualSign_dual]
    change C.paritySign * C.dualSign * (A.dualSign * C.dualSign * sc f) = C.paritySign * (A.dualSign * sc f)
    calc
      _ = C.dualSign * C.dualSign * (C.paritySign * (A.dualSign * sc f)) := by ac_rfl
      _ = _ := by rw [Int.units_mul_self, one_mul]

theorem signProduct_eq_parity (A : SignedPoints) : A.gaugeSignProduct * A.dualSign * A.ketSign =
    A.paritySign := by
  rw [SignedPoints.ketSign]
  calc
    _ = A.gaugeSignProduct * A.gaugeSignProduct * (A.dualSign * A.dualSign) * A.paritySign := by ac_rfl
    _ = _ := by rw [Int.units_mul_self, Int.units_mul_self, one_mul, one_mul]

def hermitianStructure (m : ∀ A C : SignedPoints, ops.Iso (C.sum A.bar) (A.sum C.bar).bar) :
    HermitianStructure (geometryOf m) where
  toBordismDuality := bordismDuality
  inverseDualCompRho := doubleConjugation
  rho := rho
  rho_dual A := A.rho_dual.trans (Signed.ident_comp (Signed.ident A.pt)).symm
  dagger := by
    intro A C f
    apply sc_ext
    erw [sc_post, sc_pre]
    change sc f = det (action.inv (rho A)) *
      (det (action.inv (rho C)) * (A.dualSign * C.dualSign * (A.ketSign * C.ketSign * sc f)))
    rw [det_inv, det_inv, det_rho, det_rho]
    symm
    calc
      _ = (A.gaugeSignProduct * A.dualSign * A.ketSign) * (C.gaugeSignProduct * C.dualSign * C.ketSign) *
        sc f := by ac_rfl
      _ = _ := by rw [signProduct_eq_parity, signProduct_eq_parity, f.same, Int.units_mul_self, one_mul]
  ket := by
    intro A C f
    apply sc_ext
    change A.ketSign * sc f =
      sc (ops.post (ops.pair (ops.ident C) (action.inv (eta A.bar)))
        (A.bar.dual.dualizeInput C (ops.pre (rho A) f)))
    erw [sc_post, det_pair, det_ident, det_inv, det_eta, one_mul, sc_dualizeInput, sc_pre,
      det_rho, SignedPoints.dualSign_dual, SignedPoints.paritySign_bar, SignedPoints.dualSign_bar, SignedPoints.ketSign,
        mul_assoc (A.paritySign * A.dualSign)]

theorem twice (A : SignedPoints) : ops.double A = ops.comp (doubleConjugation A) (ops.twist A) :=
  (Signed.ident_comp (Signed.twist A.pt)).symm

end Wormholes.SignModel
