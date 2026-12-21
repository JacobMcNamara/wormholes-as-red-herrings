module

public import Wormholes.IntervalBordisms
public import Wormholes.IntervalKetNaturality
public import Wormholes.IntervalConjugateBordismLaws
public import Wormholes.BoundaryGeometry

/-!
# Conjugation and boundary maps in the interval model
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalModel

open SignModel IntervalDiagram TracePairingData
open scoped Classical

def conjData : Bordisms.Conjugation cylinders where
  conj {A B} := conjugateBordism (frame A) (frame B)
  cylinder A _ _ := conjugateBordism_ident (frame A)
  natural {A B} := ketBordism_natural (frame A) (frame B)

theorem conj_comp {A B C : SignedPoints} (g : sys.Hom B C) (f : sys.Hom A B) :
    conjData.conj (sys.comp g f) = sys.comp (conjData.conj g) (conjData.conj f) :=
  conjugateBordism_comp (frame A) (frame B) (frame C) g f

theorem conj_dag {A B : SignedPoints} (f : sys.Hom A B) :
    conjData.conj (sys.dag f) = sys.dag (conjData.conj f) :=
  conjugateBordism_dag (frame A) (frame B) f

abbrev ketBordisms := cylinders.ketBordisms thermal conjData

def ops : BoundaryOps ketBordisms where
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
  double A := Signed.twist A.pt

theorem thermal_point :
    sys.bordismTrace (IntervalDiagram.ident SignedPoints.single.pt : sys.Hom SignedPoints.single SignedPoints.single) =
      Circles.single (-1) :=
  point_test.1

theorem periodic_point :
    sys.bordismTrace (ops.post (ops.twist SignedPoints.single)
      (IntervalDiagram.ident SignedPoints.single.pt : sys.Hom SignedPoints.single SignedPoints.single)) = Circles.single 1 :=
  point_test.2.1

end Wormholes.PinPair.IntervalModel
