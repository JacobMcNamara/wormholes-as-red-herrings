module

public import Wormholes.SignObject
public import Wormholes.PinPoint

/-!
# Finite sets of Pin⁻ points in signed coordinates
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.PointFrames

open SignModel PinPoint
open scoped Classical

def bit : ℤˣ ≃ Bool where
  toFun s := decide (s = -1)
  invFun b := if b then -1 else 1
  left_inv s := by
    obtain rfl|rfl := Int.units_eq_one_or s <;> decide
  right_inv b := by cases b <;> decide

@[simp] theorem bit_one : bit 1 = false := by decide
@[simp] theorem bit_neg (s : ℤˣ) : bit (-s) = !(bit s) := by
  obtain rfl|rfl := Int.units_eq_one_or s <;> decide

/-- Each point carries the two chosen directions. An enumeration merely
indexes the finite set, and is preserved by this change of coordinates. -/
structure PinPoints where
  pt : Type
  ord : Order pt
  atPt : pt → Point

def atPt (A : SignedPoints) (i : A.pt) : Point := ⟨bit (A.gaugeSign i),bit (A.normalSign i)⟩

def toPinPoints (A : SignedPoints) : PinPoints := ⟨A.pt,A.ord,atPt A⟩

def toSignedPoints (M : PinPoints) : SignedPoints :=
  ⟨M.pt,M.ord,fun i => bit.symm (M.atPt i).negativeGauge,fun i => bit.symm (M.atPt i).negativeNormal⟩

def coordinates : SignedPoints ≃ PinPoints where
  toFun := toPinPoints
  invFun := toSignedPoints
  left_inv A := by cases A; simp [toSignedPoints,toPinPoints,atPt]
  right_inv M := by
    rcases M with ⟨P,o,p⟩
    have hp : (fun i => Point.mk (bit (bit.symm (p i).negativeGauge)) (bit (bit.symm (p i).negativeNormal))) =
      p := by
      funext i
      simp
    exact congrArg (PinPoints.mk P o) hp

@[simp] theorem atPt_bar (A : SignedPoints) (i : A.pt) : atPt A.bar i = bar (atPt A i) := by
  simp [atPt,SignedPoints.bar,bar]

@[simp] theorem atPt_dual (A : SignedPoints) (i : A.pt) : atPt A.dual i = dual (atPt A i) := by
  simp [atPt,SignedPoints.dual,dual]

@[simp] theorem atPt_left (A B : SignedPoints) (i : A.pt) :
    atPt (A.sum B) (Sum.inl i) = atPt A i := rfl

@[simp] theorem atPt_right (A B : SignedPoints) (i : B.pt) :
    atPt (A.sum B) (Sum.inr i) = atPt B i := rfl

@[simp] theorem atPt_one (i : SignedPoints.single.pt) : atPt SignedPoints.single i = ⟨false,false⟩ := rfl

/-- A pointwise marked isomorphism does not have to preserve the enumeration. -/
structure Map (A B : SignedPoints) where
  pointEquiv : A.pt ≃ B.pt
  val : ∀ i, Iso (atPt A i) (atPt B (pointEquiv i))

def Map.id (A : SignedPoints) : Map A A := ⟨Equiv.refl _,fun _ => PinPoint.ident _⟩

def Map.comp {A B C : SignedPoints} (g : Map B C) (f : Map A B) : Map A C :=
  ⟨f.pointEquiv.trans g.pointEquiv,fun i => PinPoint.comp (g.val (f.pointEquiv i)) (f.val i)⟩

def Map.bar {A B : SignedPoints} (f : Map A B) : Map A.bar B.bar :=
  ⟨f.pointEquiv,fun i => (barIso (f.val i)).reindex (atPt_bar A i).symm (atPt_bar B _).symm⟩

def Map.dual {A B : SignedPoints} (f : Map A B) : Map A.dual B.dual :=
  ⟨f.pointEquiv,fun i => (inverseDualIso (f.val i)).reindex (atPt_dual A i).symm (atPt_dual B _).symm⟩

end Wormholes.PinPair.PointFrames
