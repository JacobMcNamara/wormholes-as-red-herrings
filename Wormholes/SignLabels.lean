module

public import Wormholes.SignKetBordism
public import Wormholes.SignCarrier

/-!
# Changes of labels on ordered sets of signed points

The inverse dual records the two normal signs. Conjugation also records
the two gauge signs. These factors cancel at intermediate points under
composition. The Hermitian structure uses the gauge at each source point.
-/

@[expose] public noncomputable section

namespace Wormholes.SignModel.SignedPoints

variable {A B C : SignedPoints}

def flipDual (f : Signed A.pt B.pt) : Signed A.dual.pt B.dual.pt :=
  ⟨f.pointEquiv, fun i => (A.normalSign i * B.normalSign (f.pointEquiv i)) * f.weight i⟩

def flipBar (f : Signed A.pt B.pt) : Signed A.bar.pt B.bar.pt :=
  ⟨f.pointEquiv, fun i => (A.gaugeSign i * B.gaugeSign (f.pointEquiv i)) * ((A.normalSign i * B.normalSign
    (f.pointEquiv i)) * f.weight i)⟩

def rho (A : SignedPoints) : Signed A.pt A.bar.dual.pt :=
  ⟨Equiv.refl A.pt, A.gaugeSign⟩

@[simp] theorem flipDual_pointEquiv (f : Signed A.pt B.pt) :
    (flipDual (A := A) (B := B) f).pointEquiv = f.pointEquiv := rfl

@[simp] theorem flipDual_weight (f : Signed A.pt B.pt) (i : A.pt) :
    (flipDual (A := A) (B := B) f).weight i = (A.normalSign i * B.normalSign (f.pointEquiv i)) * f.weight i :=
      rfl

@[simp] theorem flipBar_pointEquiv (f : Signed A.pt B.pt) :
    (flipBar (A := A) (B := B) f).pointEquiv = f.pointEquiv := rfl

@[simp] theorem flipBar_weight (f : Signed A.pt B.pt) (i : A.pt) :
    (flipBar (A := A) (B := B) f).weight i =
      (A.gaugeSign i * B.gaugeSign (f.pointEquiv i)) * ((A.normalSign i * B.normalSign (f.pointEquiv i)) *
        f.weight i) := rfl

@[simp] theorem rho_pointEquiv (A : SignedPoints) : A.rho.pointEquiv = Equiv.refl A.pt := rfl

@[simp] theorem rho_weight (A : SignedPoints) (i : A.pt) : A.rho.weight i = A.gaugeSign i := rfl

theorem rho_dual (A : SignedPoints) :
    Signed.comp (flipDual (A := A.bar) (B := A.bar.bar.dual) (rho A.bar)) (rho A) =
      Signed.ident A.pt := by
  apply Signed.ext
  · rfl
  · funext i
    change A.normalSign i * (-1 * A.normalSign i) * (-1 * A.gaugeSign i) * A.gaugeSign i = 1
    simp [Int.units_mul_self]

theorem rho_twist (A : SignedPoints) :
    Signed.comp (rho A.bar.dual) (rho A) = Signed.twist A.pt := by
  apply Signed.ext
  · rfl
  · funext i
    change -1 * A.gaugeSign i * A.gaugeSign i = -1
    rw [mul_assoc, Int.units_mul_self, mul_one]

theorem flipBar_of_flags (A B : SignedPoints) (f : Signed A.pt B.pt)
    (hx : ∀ i, B.gaugeSign (f.pointEquiv i) = A.gaugeSign i) (hd : ∀ i, B.normalSign (f.pointEquiv i) =
      A.normalSign i) :
    flipBar (A := A) (B := B) f = f := by
  apply Signed.ext
  · rfl
  · change (fun i : A.pt => (A.gaugeSign i * B.gaugeSign (f.pointEquiv i)) * ((A.normalSign i * B.normalSign
      (f.pointEquiv i)) * f.weight i)) = f.weight
    funext i
    rw [hx, hd, Int.units_mul_self, Int.units_mul_self, one_mul, one_mul]

theorem flipBar_reassoc (A B C : SignedPoints) :
    flipBar (A := A.sum (B.sum C)) (B := (A.sum B).sum C)
        (Signed.reassoc A.pt B.pt C.pt) = Signed.reassoc A.pt B.pt C.pt := by
  apply flipBar_of_flags <;> rintro (i | i | i) <;> rfl

end Wormholes.SignModel.SignedPoints
