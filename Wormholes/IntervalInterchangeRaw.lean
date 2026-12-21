module

public import Wormholes.IntervalEndpointGluingUnion
public import Wormholes.IntervalEndpointGluingTransport
public import Wormholes.IntervalSuccessive

/-! # Disjoint gluing and the four-block exchange -/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalGluingData
open SignModel
open scoped Classical
variable {α β γ δ : Type*}

/-- Exchanging the middle blocks exchanges the corresponding interval components. -/
theorem transport_shuffle (p : IntervalGluingData α) (q : IntervalGluingData β) (r : IntervalGluingData γ) (s : IntervalGluingData δ) :
    ((p.sum q).sum (r.sum s)).transport (Signed.withPositiveSigns (Equiv.sumSumSumComm α β γ δ)) =
      (p.sum r).sum (q.sum s) := by
  apply IntervalGluingData.ext
  · funext x
    rcases x with (x | x) | (x | x) <;>
      simp [transport, sum, Signed.withPositiveSigns, Equiv.sumSumSumComm]
  · funext x
    rcases x with (x | x) | (x | x) <;>
      simp [transport, sum, Signed.withPositiveSigns, Equiv.sumSumSumComm]
  · change (p.closed * q.closed) * (r.closed * s.closed) =
      (p.closed * r.closed) * (q.closed * s.closed)
    ac_rfl

/-- Two disjoint ready families form one ready family. -/
theorem Ready.sum {p : IntervalGluingData α} {q : IntervalGluingData β}
    {S : Finset (SignedEndpointPair α)} {T : Finset (SignedEndpointPair β)} (hp : p.Ready S) (hq : q.Ready T) :
    (p.sum q).Ready (S.image (SignedEndpointPair.inl β) ∪ T.image (SignedEndpointPair.inr α)) := by
  apply Ready.union (Ready.inl hp (Batch.valid hq))
  rw [glue_inl p q S hp (Batch.valid hq)]
  exact Ready.inr hq hp.result_valid

/-- Gluing two disjoint compatible seam families acts separately on the components. -/
theorem glue_sum (p : IntervalGluingData α) (q : IntervalGluingData β)
    (S : Finset (SignedEndpointPair α)) (T : Finset (SignedEndpointPair β)) (hp : p.Ready S) (hq : q.Ready T) :
    (p.sum q).glue (S.image (SignedEndpointPair.inl β) ∪ T.image (SignedEndpointPair.inr α)) =
      (p.glue S).sum (q.glue T) := by
  have hl := Ready.inl hp (Batch.valid hq)
  have hr : ((p.sum q).glue (S.image (SignedEndpointPair.inl β))).Ready (T.image (SignedEndpointPair.inr α)) := by
    rw [glue_inl p q S hp (Batch.valid hq)]
    exact Ready.inr hq hp.result_valid
  rw [glue_union hl hr, glue_inl p q S hp (Batch.valid hq),
    glue_inr _ q T hq hp.result_valid]

end Wormholes.PinPair.IntervalGluingData
