module

public import Wormholes.IntervalAction

/-!
# Boundary geometry of the interval model
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalModel

open SignModel IntervalDiagram TracePairingData
open scoped Classical

theorem transport_twist {α : Type*} (p : IntervalDiagram α) :
    p.transport (Signed.twist α) = p := by
  apply IntervalDiagram.ext
  apply IntervalGluingData.ext
  · rfl
  · funext x
    change (-1 : ℤˣ) * (-1) * p.gluingData.weight x = p.gluingData.weight x
    rw [Int.units_mul_self, one_mul]
  · rfl

/-- Inserting an empty input and output is tensoring by the empty cylinder. -/
theorem transport_unitL {α β : Type*} (f : IntervalBordism α β) :
    f.transport (Signed.pair (Signed.unitL α) (Signed.unitL β)) =
      IntervalDiagram.pair (IntervalDiagram.ident Empty) f := by
  apply IntervalDiagram.ext
  apply IntervalGluingData.ext
  · funext t
    rcases t with (u | a) | (u | b)
    · exact isEmptyElim u
    · cases hm : f.gluingData.mate (.inl a) <;>
        simp [IntervalDiagram.transport, IntervalDiagram.pair, IntervalGluingData.transport,
          IntervalGluingData.sum,
          Signed.pair, Signed.unitL, Signed.withPositiveSigns, Equiv.sumSumSumComm, hm]
    · exact isEmptyElim u
    · cases hm : f.gluingData.mate (.inr b) <;>
        simp [IntervalDiagram.transport, IntervalDiagram.pair, IntervalGluingData.transport,
          IntervalGluingData.sum,
          Signed.pair, Signed.unitL, Signed.withPositiveSigns, Equiv.sumSumSumComm, hm]
  · funext t
    rcases t with (u | a) | (u | b)
    · exact isEmptyElim u
    · simp [IntervalDiagram.transport, IntervalDiagram.pair, IntervalGluingData.transport,
        IntervalGluingData.sum,
        Signed.pair, Signed.unitL, Signed.withPositiveSigns, Equiv.sumSumSumComm]
    · exact isEmptyElim u
    · simp [IntervalDiagram.transport, IntervalDiagram.pair, IntervalGluingData.transport,
        IntervalGluingData.sum,
        Signed.pair, Signed.unitL, Signed.withPositiveSigns, Equiv.sumSumSumComm]
  · exact (one_mul _).symm

theorem transport_unitR {α β : Type*} (f : IntervalBordism α β) :
    f.transport (Signed.pair (Signed.unitR α) (Signed.unitR β)) =
      IntervalDiagram.pair f (IntervalDiagram.ident Empty) := by
  apply IntervalDiagram.ext
  apply IntervalGluingData.ext
  · funext t
    rcases t with (a | u) | (b | u)
    · cases hm : f.gluingData.mate (.inl a) <;>
        simp [IntervalDiagram.transport, IntervalDiagram.pair, IntervalGluingData.transport,
          IntervalGluingData.sum,
          Signed.pair, Signed.unitR, Signed.withPositiveSigns, Equiv.sumSumSumComm, hm]
    · exact isEmptyElim u
    · cases hm : f.gluingData.mate (.inr b) <;>
        simp [IntervalDiagram.transport, IntervalDiagram.pair, IntervalGluingData.transport,
          IntervalGluingData.sum,
          Signed.pair, Signed.unitR, Signed.withPositiveSigns, Equiv.sumSumSumComm, hm]
    · exact isEmptyElim u
  · funext t
    rcases t with (a | u) | (b | u)
    · simp [IntervalDiagram.transport, IntervalDiagram.pair, IntervalGluingData.transport,
        IntervalGluingData.sum,
        Signed.pair, Signed.unitR, Signed.withPositiveSigns, Equiv.sumSumSumComm]
    · exact isEmptyElim u
    · simp [IntervalDiagram.transport, IntervalDiagram.pair, IntervalGluingData.transport,
        IntervalGluingData.sum,
        Signed.pair, Signed.unitR, Signed.withPositiveSigns, Equiv.sumSumSumComm]
    · exact isEmptyElim u
  · exact (mul_one _).symm

def geometryOf (m : ∀ A C : SignedPoints, ops.Iso (C.sum A.bar) (A.sum C.bar).bar) :
    ops.BoundaryGeometry.{0} where
  action := action
  carrier := carrier
  twist_invol A := Signed.twist_invol A.pt
  twist_pair A B := Signed.twist_pair A.pt B.pt
  twist := by
    intro A B f
    erw [simul_eq]
    change f.transport (Signed.pair (Signed.twist A.pt) (Signed.twist B.pt)) = f
    rw [← Signed.twist_pair]
    exact transport_twist f
  swap := by
    intro A B C D f g
    erw [simul_eq]
    exact IntervalDiagram.pair_swap f g
  assoc := by
    intro A B C D X Y f g h
    erw [simul_eq]
    exact IntervalDiagram.pair_assoc f g h
  left := by
    intro A B f
    erw [simul_eq]
    change f.transport (Signed.pair (Signed.unitL A.pt) (Signed.unitL B.pt)) =
      IntervalDiagram.pair (IntervalDiagram.closed.symm 1) f
    rw [IntervalDiagram.closed_one]
    exact transport_unitL f
  right := by
    intro A B f
    erw [simul_eq]
    change f.transport (Signed.pair (Signed.unitR A.pt) (Signed.unitR B.pt)) =
      IntervalDiagram.pair f (IntervalDiagram.closed.symm 1)
    rw [IntervalDiagram.closed_one]
    exact transport_unitR f
  toConjugateKetBoundary := m

end Wormholes.PinPair.IntervalModel
