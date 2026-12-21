module

public import Wormholes.IntervalReflectionTrace
public import Wormholes.IntervalAssociative
public import Wormholes.IntervalDaggerTensor
public import Wormholes.IntervalInterchange
public import Wormholes.IntervalCyclic
public import Wormholes.IntervalTraceTensor
public import Wormholes.SignObject
public import Wormholes.BordismCollars

/-!
# A bordism system of signed interval diagrams retaining all circles
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalModel

open SignModel IntervalDiagram TracePairingData
open scoped Classical

scoped instance (A : SignedPoints) : Finite A.pt :=
  Finite.of_equiv (Fin A.pointCount) A.ord.enum.symm

/-- The incoming point is moved past the outgoing boundary. Its new
outward frame includes the normal and conjugation flags. -/
def frame (A : SignedPoints) (x : A.pt) : ℤˣ := -(A.gaugeSign x * A.normalSign x)

/-- This is a combinatorial system of finite signed matchings. No
comparison with smooth source manifolds is part of this definition. -/
def sys : Bordisms Circles SignedPoints where
  Hom A B := IntervalBordism A.pt B.pt
  empty := SignedPoints.empty
  disj := SignedPoints.sum
  bar := SignedPoints.bar
  comp := IntervalDiagram.comp
  dag := IntervalDiagram.dag
  pair := IntervalDiagram.pair
  ketBordism A B := IntervalDiagram.ketBordism (frame A) B.pt
  closed := IntervalDiagram.closed
  bordismTrace := IntervalDiagram.trace (-1)
  assoc := IntervalDiagram.comp_assoc
  invol := IntervalDiagram.dag_invol
  reverse := IntervalDiagram.dag_comp
  closed_comp := IntervalDiagram.closed_comp
  closed_dag := IntervalDiagram.closed_dag
  unit_in f := by erw [closed_one]; exact ident_comp f
  interchange := IntervalDiagram.interchange
  dag_pair := IntervalDiagram.dag_pair
  bordismTrace_empty := IntervalDiagram.trace_empty (-1)
  bordismTrace_pair := IntervalDiagram.trace_pair (-1)
  cyclic := IntervalDiagram.cyclic (-1)
  ketBordism_pairing {A} := IntervalDiagram.ketBordism_pairing (frame A)

def cylinders : sys.Cylinders where
  atTime A _ _ := IntervalDiagram.ident A.pt
  append _ _ _ _ _ := (ident_comp _).symm
  reflect _ _ _ := dag_ident _
  union _ _ _ _ := (pair_ident _ _).symm
  cut := by
    intro A B f
    exact ⟨1, one_pos, f, ident_comp f⟩

theorem cyl_eq (A : SignedPoints) (s : ℝ) : cylinders.cyl A s = IntervalDiagram.ident A.pt := by
  unfold Bordisms.Cylinders.cyl
  split <;> rfl

theorem thermal : cylinders.Thermal := by
  intro A
  simp only [cyl_eq]
  exact continuousOn_const

end Wormholes.PinPair.IntervalModel
