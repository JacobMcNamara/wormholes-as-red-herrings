module

public import Wormholes.IntervalDiagram

/-!
# Tensoring interval bordisms by disjoint union

After disjoint union, the middle two endpoint blocks are exchanged to
place all inputs before all outputs. This tensor respects signed
endpoint changes, ordinary exchange, and reassociation.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalDiagram
open SignModel
open scoped Classical
variable {α β γ δ ε ζ α' β' γ' δ' : Type*}

/-- Signed changes on the two summands act independently. -/
theorem transport_pair (p : IntervalDiagram α) (q : IntervalDiagram β)
    (u : Signed α γ) (v : Signed β δ) :
    (p.sum q).transport (Signed.pair u v) = (p.transport u).sum (q.transport v) :=
  IntervalDiagram.ext (p.gluingData.transport_pair q.gluingData u v)

theorem sum_transport_left (p : IntervalDiagram α) (q : IntervalDiagram β) (u : Signed α γ) :
    (p.transport u).sum q = (p.sum q).transport (Signed.pair u (Signed.ident β)) := by
  rw [transport_pair, transport_ident]

theorem sum_transport_right (p : IntervalDiagram α) (q : IntervalDiagram β) (v : Signed β γ) :
    p.sum (q.transport v) = (p.sum q).transport (Signed.pair (Signed.ident α) v) := by
  rw [transport_pair, transport_ident]

/-- Reassociation of a disjoint union is the ordinary signed reassociation. -/
theorem transport_assoc (p : IntervalDiagram α) (q : IntervalDiagram β) (r : IntervalDiagram γ) :
    ((p.sum q).sum r).transport (Signed.assoc α β γ) = p.sum (q.sum r) :=
  IntervalDiagram.ext (p.gluingData.transport_assoc q.gluingData r.gluingData)

/-- Exchange of a disjoint union is the ordinary signed sum exchange. -/
theorem transport_swap (p : IntervalDiagram α) (q : IntervalDiagram β) :
    (p.sum q).transport (Signed.swap α β) = q.sum p :=
  IntervalDiagram.ext (p.gluingData.transport_swap q.gluingData)

/-- Tensor links by disjoint union and exchange of the middle endpoint blocks. -/
def pair (f : IntervalBordism α β) (g : IntervalBordism γ δ) : IntervalBordism (α ⊕ γ) (β ⊕ δ) :=
  (f.sum g).transport (Signed.withPositiveSigns (Equiv.sumSumSumComm α β γ δ))

@[simp] theorem pair_gluingData (f : IntervalBordism α β) (g : IntervalBordism γ δ) :
    (f.pair g).gluingData = (f.gluingData.sum g.gluingData).transport
      (Signed.withPositiveSigns (Equiv.sumSumSumComm α β γ δ)) := rfl

/-- Independent signed endpoint changes commute with tensoring links. -/
theorem pair_transport (f : IntervalBordism α β) (g : IntervalBordism γ δ)
    (a : Signed α α') (b : Signed β β') (c : Signed γ γ') (d : Signed δ δ') :
    (f.pair g).transport (Signed.pair (Signed.pair a c) (Signed.pair b d)) =
      (f.transport (Signed.pair a b)).pair (g.transport (Signed.pair c d)) := by
  unfold pair
  rw [← transport_comp, ← transport_pair, ← transport_comp]
  apply congrArg (fun u => (f.sum g).transport u)
  apply Signed.ext
  · apply Equiv.ext
    rintro ((x | x) | (x | x)) <;> rfl
  · funext x
    rcases x with (x | x) | (x | x) <;>
      simp [Signed.comp, Signed.pair, Signed.withPositiveSigns, Equiv.sumSumSumComm]

/-- Exchanging tensor factors amounts to exchanging both endpoint blocks. -/
theorem pair_swap (f : IntervalBordism α β) (g : IntervalBordism γ δ) :
    (f.pair g).transport (Signed.pair (Signed.swap α γ) (Signed.swap β δ)) = g.pair f := by
  unfold pair
  rw [← transport_comp, ← transport_swap f g, ← transport_comp]
  apply congrArg (fun u => (f.sum g).transport u)
  apply Signed.ext
  · apply Equiv.ext
    rintro ((x | x) | (x | x)) <;> rfl
  · funext x
    rcases x with (x | x) | (x | x) <;>
      simp [Signed.comp, Signed.pair, Signed.withPositiveSigns, Signed.swap]

/-- Tensor reassociation agrees with reassociation of inputs and outputs. -/
theorem pair_assoc (f : IntervalBordism α β) (g : IntervalBordism γ δ) (h : IntervalBordism ε ζ) :
    ((f.pair g).pair h).transport
      (Signed.pair (Signed.assoc α γ ε) (Signed.assoc β δ ζ)) = f.pair (g.pair h) := by
  simp only [pair, sum_transport_left, sum_transport_right]
  rw [← transport_assoc f g h]
  simp only [← transport_comp]
  apply congrArg (fun u => ((f.sum g).sum h).transport u)
  apply Signed.ext
  · apply Equiv.ext
    rintro (((x | x) | (x | x)) | (x | x)) <;> rfl
  · funext x
    rcases x with ((x | x) | (x | x)) | (x | x) <;>
      simp [Signed.comp, Signed.pair, Signed.withPositiveSigns, Signed.assoc, Signed.ident]

end Wormholes.PinPair.IntervalDiagram
