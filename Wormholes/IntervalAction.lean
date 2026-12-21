module

public import Wormholes.IntervalBoundaryMaps
public import Wormholes.IntervalComposePost

/-!
# Faithful boundary action on interval diagrams
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalModel

open SignModel IntervalDiagram TracePairingData
open scoped Classical

/-- Incoming relabeling transports precisely the incoming endpoint block. -/
theorem pre_eq {A B C : SignedPoints} (u : ops.Iso A B) (f : sys.Hom A C) :
    ops.pre u f = (show IntervalDiagram.IntervalBordism A.pt C.pt from f).transport
      (Signed.pair u (Signed.ident C.pt)) := by
  change Signed A.pt B.pt at u
  change IntervalBordism A.pt C.pt at f
  change (f.dag.transport (Signed.pair (Signed.ident C.pt) u)).dag = _
  rw [IntervalDiagram.dag_transport, IntervalDiagram.dag_dag]

/-- Simultaneously relabeling the two boundaries is ordinary signed transport. -/
theorem simul_eq {A B C D : SignedPoints} (u : ops.Iso A B) (v : ops.Iso C D)
    (f : sys.Hom A C) :
    ops.post v (ops.pre u f) = (show IntervalDiagram.IntervalBordism A.pt C.pt from f).transport
      (Signed.pair u v) := by
  change Signed A.pt B.pt at u
  change Signed C.pt D.pt at v
  change IntervalBordism A.pt C.pt at f
  erw [pre_eq]
  change (f.transport (Signed.pair u (Signed.ident C.pt))).transport
    (Signed.pair (Signed.ident B.pt) v) = _
  rw [← IntervalDiagram.transport_comp, ← Signed.pair_comp,
    Signed.ident_comp, Signed.comp_ident]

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
  ident := IntervalDiagram.post_ident
  comp := by
    intro X A B C u v x
    exact (IntervalDiagram.post_post u v x).symm
  pair := by
    intro A B C E X Y u v x y
    change (IntervalDiagram.pair x y).transport
      (Signed.pair (Signed.ident (X.pt ⊕ Y.pt)) (Signed.pair u v)) =
      IntervalDiagram.pair (x.transport (Signed.pair (Signed.ident X.pt) u))
        (y.transport (Signed.pair (Signed.ident Y.pt) v))
    simpa only [Signed.pair_ident] using
      IntervalDiagram.pair_transport x y (Signed.ident X.pt) u (Signed.ident Y.pt) v
  post_comp := IntervalDiagram.post_comp
  comp_relabel := by
    intro A B C E u f g
    change Signed A.pt B.pt at u
    change IntervalBordism A.pt E.pt at f
    change IntervalBordism C.pt A.pt at g
    erw [pre_eq]
    change IntervalDiagram.comp (f.transport (Signed.pair u (Signed.ident E.pt)))
      (g.transport (Signed.pair (Signed.ident C.pt) u)) = IntervalDiagram.comp f g
    rw [← IntervalDiagram.transport_compose, Signed.pair_ident, IntervalDiagram.transport_ident]

end Wormholes.PinPair.IntervalModel
