module

public import Wormholes.SignOps
public import Wormholes.SignOrderSwap

/-!
# Evaluating boundary permutations and gluing as scalars
-/

@[expose] public noncomputable section

namespace Wormholes.SignModel

open TracePairingData
variable {A B C D : SignedPoints}

def det (u : ops.Iso A B) : ℤˣ := A.ord.det B.ord u

def sc (f : sys.tracePairingData.Hom A B) : ℤˣ := f.val

theorem sc_ext {f g : sys.tracePairingData.Hom A B} (h : sc f = sc g) : f = g := Arrow.ext h

@[simp] theorem sc_post (u : ops.Iso B C) (f : sys.tracePairingData.Hom A B) :
    sc (ops.post u f) = det u * sc f := rfl

@[simp] theorem sc_pre (u : ops.Iso A C) (f : sys.tracePairingData.Hom A B) :
    sc (ops.pre u f) = det u * sc f := rfl

@[simp] theorem sc_comp (g : sys.tracePairingData.Hom B C) (f : sys.tracePairingData.Hom A B) :
    sc (sys.tracePairingData.comp g f) = sc g * sc f := rfl

@[simp] theorem sc_pair (f : sys.tracePairingData.Hom A B) (g : sys.tracePairingData.Hom C D) :
    sc (sys.tensor.pair f g) = sc f * sc g := rfl

@[simp] theorem sc_dag (f : sys.tracePairingData.Hom A B) :
    sc (sys.tracePairingData.dag f) = sc f := rfl

@[simp] theorem sc_ketBordism (f : sys.tracePairingData.Hom A B) :
    sc (ketBordisms.ketBordism A B f) = A.ketSign * sc f := rfl

@[simp] theorem sc_empty : sc (sys.spatial.closed.symm 1) = 1 := rfl

@[simp] theorem det_ident (A : SignedPoints) : det (ops.ident A) = 1 := Order.det_ident A.ord

@[simp] theorem det_twist (A : SignedPoints) : det (ops.twist A) = A.paritySign := Order.det_twist A.ord

@[simp] theorem det_double (A : SignedPoints) : det (ops.double A) = A.paritySign := det_twist A

@[simp] theorem det_comp (g : ops.Iso B C) (f : ops.Iso A B) :
    det (ops.comp g f) = det g * det f := Order.det_comp A.ord B.ord C.ord g f

@[simp] theorem det_pair (f : ops.Iso A B) (g : ops.Iso C D) :
    det (ops.pair f g) = det f * det g := Order.det_pair A.ord B.ord C.ord D.ord f g

@[simp] theorem det_inv (f : ops.Iso A B) : det (action.inv f) = det f := by
  have h := det_comp (action.inv f) f
  rw [action.inv_comp, det_ident] at h
  exact (Arrow.eq_iff _ _).mpr (h.trans (mul_comm _ _))

@[simp] theorem det_swap (A B : SignedPoints) : det (ops.swap A B) = A.cross B :=
  (Order.det_withPositiveSigns (A.ord.sum B.ord) (B.ord.sum A.ord) (Equiv.sumComm _ _)).trans
    (Order.char_sumComm A.ord B.ord)

@[simp] theorem det_assoc (A B C : SignedPoints) : det (ops.assoc A B C) = 1 :=
  (Order.det_withPositiveSigns ((A.ord.sum B.ord).sum C.ord) (A.ord.sum (B.ord.sum C.ord))
    (Equiv.sumAssoc _ _ _)).trans (Order.char_sumAssoc A.ord B.ord C.ord)

@[simp] theorem det_reassoc (A B C : SignedPoints) : det (ops.reassoc A B C) = 1 :=
  (Order.det_withPositiveSigns (A.ord.sum (B.ord.sum C.ord)) ((A.ord.sum B.ord).sum C.ord)
    (Equiv.sumAssoc _ _ _).symm).trans
      ((Order.char_symm _ _ _).trans (Order.char_sumAssoc A.ord B.ord C.ord))

@[simp] theorem det_unitL (A : SignedPoints) : det (ops.unitL A) = 1 :=
  (Order.det_withPositiveSigns A.ord (Order.empty.sum A.ord) (Equiv.emptySum _ _).symm).trans
    (Order.char_unitor_left_symm A.ord)

@[simp] theorem det_unitR (A : SignedPoints) : det (ops.unitR A) = 1 :=
  (Order.det_withPositiveSigns A.ord (A.ord.sum Order.empty) (Equiv.sumEmpty _ _).symm).trans
    (Order.char_unitor_right_symm A.ord)

end Wormholes.SignModel
