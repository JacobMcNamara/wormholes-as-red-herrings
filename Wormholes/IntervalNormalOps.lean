module

public import Wormholes.IntervalNormalConjugation

/-!
# Boundary operations for the signed interval with conjugation given by the normal

The identification with the double conjugate is the identity on signed
points. The twist θ acts by −1 at every point and still enters the trace
that gives the positive partition function on the thermal circle.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalModel.NormalConjugation

open SignModel IntervalDiagram TracePairingData

theorem normalCyl_eq (A : SignedPoints) (s : ℝ) :
    collars.cyl A s = IntervalDiagram.ident A.pt := cyl_eq A s

theorem normalThermal : collars.Thermal := thermal

abbrev normalKetBordisms := collars.ketBordisms normalThermal conjugation

/-- Identify the double conjugate by equality, retaining the twist θ. -/
def normalOps : BoundaryOps normalKetBordisms where
  Iso A B := Signed A.pt B.pt
  post := IntervalDiagram.post
  ident A := Signed.ident A.pt
  comp := Signed.comp
  pair := Signed.pair
  unitL A := Signed.unitL A.pt
  unitR A := Signed.unitR A.pt
  assoc A B C := Signed.assoc A.pt B.pt C.pt
  reassoc A B C := Signed.reassoc A.pt B.pt C.pt
  swap A B := Signed.swap A.pt B.pt
  twist A := Signed.twist A.pt
  double := doubleConjugation

theorem normalPre_eq {A B C : SignedPoints} (u : normalOps.Iso A B) (f : source.Hom A C) :
    normalOps.pre u f = (show IntervalDiagram.IntervalBordism A.pt C.pt from f).transport
      (Signed.pair u (Signed.ident C.pt)) :=
  pre_eq (A := A) (B := B) (C := C) u f

theorem normalSimul_eq {A B C D : SignedPoints} (u : normalOps.Iso A B)
    (v : normalOps.Iso C D) (f : source.Hom A C) :
    normalOps.post v (normalOps.pre u f) = (show IntervalDiagram.IntervalBordism A.pt C.pt from f).transport
      (Signed.pair u v) :=
  simul_eq (A := A) (B := B) (C := C) (D := D) u v f

def normalAction : normalOps.BoundaryAction where
  inv := action.inv
  inv_comp := action.inv_comp
  comp_inv := action.comp_inv
  ident := action.ident
  comp := action.comp
  pair := action.pair
  post_comp := action.post_comp
  comp_relabel := action.comp_relabel

def normalCarrier : normalOps.FaithfulCarrier.{0} where
  carrier := carrier.carrier
  empty := carrier.empty
  tensor := carrier.tensor
  map := carrier.map
  faithful {A B} := carrier.faithful (A := A) (B := B)
  ident := carrier.ident
  comp := carrier.comp
  pair := carrier.pair
  unitL := carrier.unitL
  unitR := carrier.unitR
  assoc := carrier.assoc
  reassoc := carrier.reassoc
  swap := carrier.swap

def normalGeometryOf
    (m : ∀ A C : SignedPoints, normalOps.Iso (C.sum A.bar) (A.sum C.bar).bar) :
    normalOps.BoundaryGeometry.{0} where
  action := normalAction
  carrier := normalCarrier
  twist_invol := (geometryOf m).twist_invol
  twist_pair := (geometryOf m).twist_pair
  twist := (geometryOf m).twist
  swap := (geometryOf m).swap
  assoc := (geometryOf m).assoc
  left := (geometryOf m).left
  right := (geometryOf m).right
  toConjugateKetBoundary := m

/-- Conjugation using the outward normal leaves the two traces unchanged. -/
def normalClosure : normalOps.Supertrace where
  str := closure.str
  trace_eq_supertrace_twist := closure.trace_eq_supertrace_twist

theorem normalCross : normalClosure.CrossJoining := cross_joining

end Wormholes.PinPair.IntervalModel.NormalConjugation
