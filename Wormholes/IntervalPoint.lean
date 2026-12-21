module

public import Wormholes.IntervalBoundaryMaps
public import Wormholes.IntervalComposePost

/-!
# The one-point cylinder and the insertion of a cup
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalModel

open SignModel IntervalDiagram TracePairingData
open scoped Classical

def doubleConjugation (A : SignedPoints) : ops.Iso A A.bar.bar := Signed.ident A.pt
def point : sys.Hom SignedPoints.single SignedPoints.single := IntervalDiagram.ident (Fin 1)
def barPoint : sys.Hom SignedPoints.single.bar SignedPoints.single.bar := IntervalDiagram.ident (Fin 1)
def forward : ops.Iso SignedPoints.single SignedPoints.single.bar := Signed.ident (Fin 1)
def back : ops.Iso SignedPoints.single.bar SignedPoints.single.bar.bar := Signed.twist (Fin 1)

theorem square : ops.comp back forward = ops.comp (doubleConjugation SignedPoints.single)
    (ops.twist SignedPoints.single) :=
  (Signed.comp_ident (Signed.twist (Fin 1))).trans (Signed.ident_comp _).symm

theorem dag_weight {α β : Type*} (f : IntervalBordism α β) (x : β ⊕ α) :
    f.dag.gluingData.weight x = - f.gluingData.weight (Sum.swap x) := by
  change (1 : ℤˣ) * 1 * f.gluingData.reflect.weight (Sum.swap x) = _
  rw [one_mul,one_mul,IntervalGluingData.reflect_weight_active _ _ (f.full _)]

theorem conjugate_point : conjData.conj (ops.post forward point) = ops.post back barPoint := by
  change conjugateBordism (frame SignedPoints.single) (frame SignedPoints.single.bar)
    (post (Signed.ident (Fin 1)) (IntervalDiagram.ident (Fin 1))) =
    post (Signed.twist (Fin 1)) (IntervalDiagram.ident (Fin 1))
  erw [post_ident]
  apply IntervalDiagram.ext
  apply IntervalGluingData.ext
  · funext x; cases x <;> rfl
  · funext x
    erw [conjugateBordism, dag_weight]
    cases x <;> rfl
  · rfl

theorem ketBordism_point :
    ops.post (ops.pair (ops.twist SignedPoints.single) (ops.ident SignedPoints.single.bar))
        (ketBordisms.ketBordism SignedPoints.single SignedPoints.single point) =
      ketBordisms.ketBordism SignedPoints.single SignedPoints.single (ops.post (ops.twist SignedPoints.single)
        point) := by
  apply IntervalDiagram.ext
  apply IntervalGluingData.ext
  · funext x
    rcases x with x|(x|x)
    · exact isEmptyElim (α := Empty) x
    · rfl
    · rfl
  · funext x
    rcases x with x|(x|x)
    · exact isEmptyElim (α := Empty) x
    · rfl
    · rfl
  · rfl

namespace OnePointContraction

abbrev PointIndex := Fin 1
abbrev Triple := (PointIndex ⊕ PointIndex) ⊕ PointIndex

def firstPoint : Triple := .inl (.inl 0)
def secondPoint : Triple := .inl (.inr 0)
def thirdPoint : Triple := .inr 0

def left : IntervalBordism PointIndex Triple :=
  (IntervalDiagram.pair (IntervalDiagram.ketBordism (frame SignedPoints.single) PointIndex
    (IntervalDiagram.ident PointIndex)) (IntervalDiagram.ident PointIndex)).transport
    (Signed.pair (Signed.inv (Signed.unitL PointIndex)) (Signed.ident Triple))

theorem insert_eq :
    ops.insertLeft SignedPoints.single point point point = left :=
  comp_post_ident (Signed.unitL PointIndex)
    (IntervalDiagram.pair (IntervalDiagram.ketBordism (frame SignedPoints.single) PointIndex
      (IntervalDiagram.ident PointIndex)) (IntervalDiagram.ident PointIndex))

def rev : Signed Triple Triple := ops.exchangeOuterLeft SignedPoints.single SignedPoints.single.bar

def gluingData : IntervalGluingData ((PointIndex ⊕ Triple) ⊕ (Triple ⊕ PointIndex)) :=
    (post rev left).gluingData.sum left.dag.gluingData

end OnePointContraction

end Wormholes.PinPair.IntervalModel
