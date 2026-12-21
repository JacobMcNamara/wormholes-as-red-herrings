module

public import Wormholes.SignSystem
public import Wormholes.SignCharacter
public import Wormholes.BoundaryGeometry

/-!
# The action of boundary relabeling on scalar arrows
-/

@[expose] public noncomputable section

namespace Wormholes.SignModel

open TracePairingData

def ops : BoundaryOps ketBordisms where
  Iso A B := Signed A.pt B.pt
  post {A B C} f g := (⟨g.same.trans (congrArg parity (Order.size_eq B.ord C.ord f.pointEquiv)),
    B.ord.det C.ord f * g.val⟩ : SignedPoints.Hom A C)
  ident A := Signed.ident A.pt
  comp := Signed.comp
  pair := Signed.pair
  unitL A := Signed.unitL A.pt
  unitR A := Signed.unitR A.pt
  assoc A B C := Signed.assoc A.pt B.pt C.pt
  reassoc A B C := Signed.reassoc A.pt B.pt C.pt
  swap A B := Signed.swap A.pt B.pt
  twist A := Signed.twist A.pt
  double A := Signed.twist A.pt

def carrier : ops.FaithfulCarrier where
  carrier A := A.pt × ℤˣ
  empty := inferInstanceAs (IsEmpty (Empty × ℤˣ))
  tensor A B := Signed.split A.pt B.pt
  map := Signed.act
  faithful := by intro A B f g h; exact Signed.faithful h
  ident A := Signed.act_ident A.pt
  comp := Signed.act_comp
  pair := Signed.act_pair
  unitL A := Signed.act_unitL A.pt
  unitR A := Signed.act_unitR A.pt
  assoc A B C := Signed.act_assoc A.pt B.pt C.pt
  reassoc A B C := Signed.act_reassoc A.pt B.pt C.pt
  swap A B := Signed.act_swap A.pt B.pt

def action : ops.BoundaryAction where
  inv := Signed.inv
  inv_comp := Signed.inv_comp
  comp_inv := Signed.comp_inv
  ident := by
    intro X A x
    apply Arrow.ext
    change A.ord.det A.ord (Signed.ident A.pt) * x.val = x.val
    rw [Order.det_ident, one_mul]
  comp := by
    intro X A B C u v x
    apply Arrow.ext
    change A.ord.det C.ord (Signed.comp u v) * x.val =
      B.ord.det C.ord u * (A.ord.det B.ord v * x.val)
    erw [Order.det_comp A.ord B.ord C.ord, mul_assoc]
  pair := by
    intro A B C E X Y u v x y
    apply Arrow.ext
    change (A.ord.sum C.ord).det (B.ord.sum E.ord) (Signed.pair u v) * (x.val * y.val) =
      A.ord.det B.ord u * x.val * (C.ord.det E.ord v * y.val)
    erw [Order.det_pair, mul_mul_mul_comm]
  post_comp := by
    intro A B C E u f g
    exact Arrow.ext (mul_assoc _ _ _)
  comp_relabel := by
    intro A B C E u f g
    apply Arrow.ext
    change A.ord.det B.ord u * f.val * (A.ord.det B.ord u * g.val) = f.val * g.val
    rw [mul_mul_mul_comm, Int.units_mul_self, one_mul]

end Wormholes.SignModel
