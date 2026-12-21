module

public import Wormholes.SignObject
public import Wormholes.SignWeight

/-!
# The signs in duality and in the ket bordism

For f : A → B, `dualSign` is the factor for viewing f as a bordism
∅ → B ⊔ A^∨. The factor `ketSign` gives |f⟩_Bord : ∅ → B ⊔ Ā (3.31).
It includes the product of gauge signs and (−1) raised to the number
of points of A, as well as the factor for duality.
-/

@[expose] public noncomputable section

namespace Wormholes.SignModel

namespace SignedPoints

variable (A B : SignedPoints)
def gaugeSignProduct := A.ord.weight A.gaugeSign
def normalSignProduct := A.ord.weight A.normalSign
def dualSign := reversal A.pointCount * A.normalSignProduct
def ketSign := A.paritySign * A.dualSign * A.gaugeSignProduct

@[simp] theorem gaugeSignProduct_bar : A.bar.gaugeSignProduct = A.paritySign * A.gaugeSignProduct := by
  change A.ord.weight (fun i => -1 * A.gaugeSign i) = _
  rw [Order.weight_mul, Order.weight_const]
  rfl

@[simp] theorem normalSignProduct_dual : A.dual.normalSignProduct = A.paritySign * A.normalSignProduct := by
  change A.ord.weight (fun i => -1 * A.normalSign i) = _
  rw [Order.weight_mul, Order.weight_const]
  rfl

@[simp] theorem gaugeSignProduct_dual : A.dual.gaugeSignProduct = A.gaugeSignProduct := rfl
@[simp] theorem normalSignProduct_bar : A.bar.normalSignProduct = A.normalSignProduct := rfl
@[simp] theorem gaugeSignProduct_sum : (A.sum B).gaugeSignProduct = A.gaugeSignProduct * B.gaugeSignProduct := Order.weight_sum _ _ _ _
@[simp] theorem normalSignProduct_sum : (A.sum B).normalSignProduct = A.normalSignProduct * B.normalSignProduct := Order.weight_sum _ _ _ _
@[simp] theorem dualSign_bar : A.bar.dualSign = A.dualSign := rfl
@[simp] theorem dualSign_dual : A.dual.dualSign = A.paritySign * A.dualSign := by
  rw [dualSign,pointCount_dual,normalSignProduct_dual,dualSign]
  ac_rfl

@[simp] theorem ketSign_bar : A.bar.ketSign = A.paritySign * A.ketSign := by
  rw [ketSign, paritySign_bar, dualSign_bar, gaugeSignProduct_bar, ketSign]
  ac_rfl

theorem dualSign_sum : (A.sum B).dualSign = A.cross B * (A.dualSign * B.dualSign) := by
  simp only [dualSign,pointCount_sum,reversal_add,normalSignProduct_sum,cross]
  ac_rfl

theorem ketSign_sum : (A.sum B).ketSign = A.cross B * (A.ketSign * B.ketSign) := by
  simp only [ketSign,dualSign_sum,paritySign_sum,gaugeSignProduct_sum]
  ac_rfl

def ketBordism : Hom A B ≃ Hom empty (B.sum A.bar) :=
  Arrow.equivalence (by rw [paritySign_empty,paritySign_sum,paritySign_bar]; exact Arrow.eq_iff _ _) A.ketSign

def dualizeInput : Hom A B ≃ Hom empty (B.sum A.dual) :=
  Arrow.equivalence (by rw [paritySign_empty,paritySign_sum,paritySign_dual]; exact Arrow.eq_iff _ _) A.dualSign

def conjugate {A B : SignedPoints} (f : Hom A B) : Hom A.bar B.bar :=
  ⟨f.same, A.ketSign * B.ketSign * f.val⟩

def dualHom {A B : SignedPoints} (f : Hom A B) : Hom B.dual A.dual :=
  ⟨f.same.symm, A.dualSign * B.dualSign * f.val⟩

@[simp] theorem ketBordism_val (f : Hom A B) : (A.ketBordism B f).val = A.ketSign * f.val := rfl
@[simp] theorem dualizeInput_val (f : Hom A B) : (A.dualizeInput B f).val = A.dualSign * f.val := rfl

@[simp] theorem conjugate_val {A B : SignedPoints} (f : Hom A B) :
    (conjugate (A := A) (B := B) f).val = A.ketSign * B.ketSign * f.val := rfl

@[simp] theorem conjugate_endo {A : SignedPoints} (f : Hom A A) :
    (conjugate (A := A) (B := A) f).val = f.val := by
  rw [conjugate_val, Int.units_mul_self, one_mul]

end SignedPoints

end Wormholes.SignModel
