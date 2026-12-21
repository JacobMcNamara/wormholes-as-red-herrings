module

public import Wormholes.StabilizedMatching
public import Wormholes.StabilizedStrandMaps

/-!
# Transport of complete matchings under endpoint relabeling
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.Stable

open PinPoint PinPoint.Stable
open scoped Classical

open SignModel

variable {α β : Type*} {m : Ends α} {n : Ends β} (f : Signed α β)

def atChange (m : Ends α) (n : Ends β) (x : α) : FrameLifts :=
  realize (signedIso (m.pointData x) (n.pointData (f.pointEquiv x)) (f.weight x))

theorem label_transport (p : IntervalDiagram α) (hi : ∀ x, n.input (f.pointEquiv x) = m.input x) (x : α) :
    (ofDiagram n (p.transport f)).label (f.pointEquiv x) =
      atChange f m n (p.gluingData.mate x) * (ofDiagram m p).label x * (atChange f m n x)⁻¹ := by
  change strand (n.pointData (f.pointEquiv x)) (n.pointData ((p.gluingData.transport f).mate (f.pointEquiv x)))
    (n.input (f.pointEquiv x)) (n.input ((p.gluingData.transport f).mate (f.pointEquiv x)))
    ((p.gluingData.transport f).weight (f.pointEquiv x)) = _
  rw [IntervalGluingData.transport_mate,IntervalGluingData.transport_weight,hi,hi]
  exact strand_relabel _ _ _ _ _ _ _ _ _

theorem ofDiagram_ext (p : IntervalDiagram α) (q : IntervalDiagram β)
    (hi : ∀ x, n.input (f.pointEquiv x) = m.input x)
    (hm : ∀ x, q.gluingData.mate (f.pointEquiv x) = f.pointEquiv (p.gluingData.mate x))
    (hl : ∀ x, (ofDiagram n q).label (f.pointEquiv x) =
      atChange f m n (p.gluingData.mate x) * (ofDiagram m p).label x * (atChange f m n x)⁻¹)
    (hc : q.gluingData.closed = p.gluingData.closed) : q = p.transport f := by
  apply (matchingEquiv n).injective
  apply Matching.ext
  · funext y
    obtain ⟨x,rfl⟩ := f.pointEquiv.surjective y
    exact (hm x).trans (p.gluingData.transport_mate f x).symm
  · funext y
    obtain ⟨x,rfl⟩ := f.pointEquiv.surjective y
    exact (hl x).trans (label_transport f p hi x).symm
  · exact congrArg circleEquiv hc

theorem withPositiveSigns_ext (e : α ≃ β) (p : IntervalDiagram α) (q : IntervalDiagram β)
    (hm : ∀ x, q.gluingData.mate (e x) = e (p.gluingData.mate x))
    (hw : ∀ x, q.gluingData.weight (e x) = p.gluingData.weight x) (hc : q.gluingData.closed =
      p.gluingData.closed) :
    q = p.transport (Signed.withPositiveSigns e) := by
  apply IntervalDiagram.ext
  apply IntervalGluingData.ext
  · funext y
    obtain ⟨x,rfl⟩ := e.surjective y
    exact (hm x).trans (p.gluingData.transport_mate (Signed.withPositiveSigns e) x).symm
  · funext y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [hw]
    simpa only [IntervalDiagram.transport_gluingData,Signed.withPositiveSigns_pointEquiv,Signed.withPositiveSigns_weight,one_mul] using
      (p.gluingData.transport_weight (Signed.withPositiveSigns e) x).symm
  · exact hc

end Wormholes.PinPair.Stable
