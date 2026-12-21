module

public import Wormholes.SignOrder
public import Wormholes.SignArrow

/-!
# Ordered finite sets of points with a normal sign and a gauge sign

The auxiliary sign category distinguishes conjugation, which reverses
the gauge sign x, from passage to the dual, which reverses the normal
sign d. Both operations preserve the points and their enumeration.
-/

@[expose] public noncomputable section

namespace Wormholes.SignModel

/-- An ordered finite set of points. Each point has two independent
signs. Disjoint union is implemented by a tagged sum. -/
structure SignedPoints where
  pt : Type
  ord : Order pt
  gaugeSign : pt → ℤˣ
  normalSign : pt → ℤˣ

namespace SignedPoints
variable (A B C : SignedPoints)

def empty : SignedPoints := ⟨Empty, Order.empty, Empty.elim, Empty.elim⟩
def sum : SignedPoints := ⟨A.pt ⊕ B.pt, A.ord.sum B.ord, Sum.elim A.gaugeSign B.gaugeSign,
    Sum.elim A.normalSign B.normalSign⟩
def bar : SignedPoints := ⟨A.pt, A.ord, fun i => -1 * A.gaugeSign i, A.normalSign⟩
def dual : SignedPoints := ⟨A.pt, A.ord, A.gaugeSign, fun i => -1 * A.normalSign i⟩
def pointCount := A.ord.pointCount
def paritySign := parity A.pointCount
def cross := crossing A.pointCount B.pointCount

def single : SignedPoints := ⟨Fin 1, ⟨1,Equiv.refl _⟩, fun _ => 1, fun _ => 1⟩

@[simp] theorem pointCount_sum : (A.sum B).pointCount = A.pointCount + B.pointCount := rfl
@[simp] theorem pointCount_empty : empty.pointCount = 0 := rfl
@[simp] theorem pointCount_bar : A.bar.pointCount = A.pointCount := rfl
@[simp] theorem pointCount_dual : A.dual.pointCount = A.pointCount := rfl
@[simp] theorem paritySign_sum : (A.sum B).paritySign = A.paritySign * B.paritySign := parity_add _ _
@[simp] theorem paritySign_empty : empty.paritySign = 1 := parity_zero
@[simp] theorem paritySign_bar : A.bar.paritySign = A.paritySign := rfl
@[simp] theorem paritySign_dual : A.dual.paritySign = A.paritySign := rfl
@[simp] theorem paritySign_single : single.paritySign = -1 := parity_one
@[simp] theorem bar_bar : A.bar.bar = A := by
  have h : (fun i => (-1:ℤˣ) * (-1 * A.gaugeSign i)) = A.gaugeSign :=
    funext fun i => cancel_twice _ _
  unfold bar
  dsimp only
  rw [h]

@[simp] theorem dual_dual : A.dual.dual = A := by
  have h : (fun i => (-1:ℤˣ) * (-1 * A.normalSign i)) = A.normalSign :=
    funext fun i => cancel_twice _ _
  unfold dual
  dsimp only
  rw [h]

theorem bar_dual : A.bar.dual = A.dual.bar := rfl

abbrev Hom := Arrow A.paritySign B.paritySign

def pair {A B C D : SignedPoints} (f : Hom A B) (g : Hom C D) : Hom (A.sum C) (B.sum D) :=
  ⟨by rw [paritySign_sum, paritySign_sum, f.same, g.same], f.val * g.val⟩

@[simp] theorem pair_val {A B C D : SignedPoints} (f : Hom A B) (g : Hom C D) :
    (pair (A := A) (B := B) (C := C) (D := D) f g).val = f.val * g.val := rfl

end SignedPoints

end Wormholes.SignModel
