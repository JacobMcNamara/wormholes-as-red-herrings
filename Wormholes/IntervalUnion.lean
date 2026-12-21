module

public import Wormholes.IntervalTransport

/-!
# Disjoint union of interval diagrams

Sewing in one summand preserves the other summand. Signed relabeling
commutes with disjoint union and with its associativity and exchange maps.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair
open SignModel
open scoped Classical
variable {α β γ δ : Type*}

namespace SignedEndpointPair

/-- Include a seam in the left summand. -/
def inl (β : Type*) (s : SignedEndpointPair α) : SignedEndpointPair (α ⊕ β) := ⟨Sum.inl s.leftEndpoint,
    Sum.inl s.rightEndpoint, s.gluingSign⟩

/-- Include a seam in the right summand. -/
def inr (α : Type*) (s : SignedEndpointPair β) : SignedEndpointPair (α ⊕ β) := ⟨Sum.inr s.leftEndpoint,
    Sum.inr s.rightEndpoint, s.gluingSign⟩

@[simp] theorem inl_leftEndpoint (s : SignedEndpointPair α) : (s.inl β).leftEndpoint = Sum.inl s.leftEndpoint := rfl
@[simp] theorem inl_rightEndpoint (s : SignedEndpointPair α) : (s.inl β).rightEndpoint = Sum.inl s.rightEndpoint := rfl
@[simp] theorem inl_gluingSign (s : SignedEndpointPair α) : (s.inl β).gluingSign = s.gluingSign := rfl
@[simp] theorem inr_leftEndpoint (s : SignedEndpointPair β) : (s.inr α).leftEndpoint = Sum.inr s.leftEndpoint := rfl
@[simp] theorem inr_rightEndpoint (s : SignedEndpointPair β) : (s.inr α).rightEndpoint = Sum.inr s.rightEndpoint := rfl
@[simp] theorem inr_gluingSign (s : SignedEndpointPair β) : (s.inr α).gluingSign = s.gluingSign := rfl

@[simp] theorem inl_away_inl (s : SignedEndpointPair α) (x : α) :
    (s.inl β).Away (Sum.inl x) ↔ s.Away x := by simp [inl, Away]
@[simp] theorem inl_away_inr (s : SignedEndpointPair α) (x : β) :
    (s.inl β).Away (Sum.inr x) := by simp [inl, Away]
@[simp] theorem inr_away_inr (s : SignedEndpointPair β) (x : β) :
    (s.inr α).Away (Sum.inr x) ↔ s.Away x := by simp [inr, Away]
@[simp] theorem inr_away_inl (s : SignedEndpointPair β) (x : α) :
    (s.inr α).Away (Sum.inl x) := by simp [inr, Away]

@[simp] theorem inl_sep_inl (s t : SignedEndpointPair α) :
    (s.inl β).Sep (t.inl β) ↔ s.Sep t := by simp [Sep, inl, Away]
@[simp] theorem inr_sep_inr (s t : SignedEndpointPair β) :
    (s.inr α).Sep (t.inr α) ↔ s.Sep t := by simp [Sep, inr, Away]
@[simp] theorem inl_sep_inr (s : SignedEndpointPair α) (t : SignedEndpointPair β) :
    (s.inl β).Sep (t.inr α) := by simp [Sep, inr]
@[simp] theorem inr_sep_inl (s : SignedEndpointPair β) (t : SignedEndpointPair α) :
    (s.inr α).Sep (t.inl β) := by simp [Sep, inl]

@[simp] theorem inl_flip (s : SignedEndpointPair α) : (s.inl β).flip = s.flip.inl β := rfl
@[simp] theorem inr_flip (s : SignedEndpointPair β) : (s.inr α).flip = s.flip.inr α := rfl

@[simp] theorem transport_pair_inl (s : SignedEndpointPair α) (f : Signed α γ) (g : Signed β δ) :
    (s.inl β).transport (Signed.pair f g) = (s.transport f).inl δ := by
  ext <;> simp [transport, inl, Signed.pair]

@[simp] theorem transport_pair_inr (s : SignedEndpointPair β) (f : Signed α γ) (g : Signed β δ) :
    (s.inr α).transport (Signed.pair f g) = (s.transport g).inr γ := by
  ext <;> simp [transport, inr, Signed.pair]

end SignedEndpointPair

namespace IntervalGluingData

/-- Union of two partial diagrams on disjoint endpoint sets. -/
def sum (p : IntervalGluingData α) (q : IntervalGluingData β) : IntervalGluingData (α ⊕ β) where
  mate := Sum.map p.mate q.mate
  weight := Sum.elim p.weight q.weight
  closed := p.closed * q.closed

@[simp] theorem sum_mate_inl (p : IntervalGluingData α) (q : IntervalGluingData β) (x : α) :
    (p.sum q).mate (.inl x) = .inl (p.mate x) := rfl
@[simp] theorem sum_mate_inr (p : IntervalGluingData α) (q : IntervalGluingData β) (x : β) :
    (p.sum q).mate (.inr x) = .inr (q.mate x) := rfl
@[simp] theorem sum_weight_inl (p : IntervalGluingData α) (q : IntervalGluingData β) (x : α) :
    (p.sum q).weight (.inl x) = p.weight x := rfl
@[simp] theorem sum_weight_inr (p : IntervalGluingData α) (q : IntervalGluingData β) (x : β) :
    (p.sum q).weight (.inr x) = q.weight x := rfl
@[simp] theorem sum_closed (p : IntervalGluingData α) (q : IntervalGluingData β) :
    (p.sum q).closed = p.closed * q.closed := rfl

/-- Disjoint union preserves validity. -/
theorem Valid.sum {p : IntervalGluingData α} {q : IntervalGluingData β} (hp : p.Valid) (hq : q.Valid) :
    (p.sum q).Valid where
  inv := by
    intro x
    cases x with
    | inl x => simpa using congrArg (Sum.inl (β := β)) (hp.inv x)
    | inr x => simpa using congrArg (Sum.inr (α := α)) (hq.inv x)
  fixed := by
    intro x hx
    cases x with
    | inl x => exact hp.fixed x (Sum.inl.inj hx)
    | inr x => exact hq.fixed x (Sum.inr.inj hx)
  rev := by
    intro x hx
    cases x with
    | inl x => exact hp.rev x (fun h => hx (congrArg Sum.inl h))
    | inr x => exact hq.rev x (fun h => hx (congrArg Sum.inr h))

@[simp] theorem sum_can_inl (p : IntervalGluingData α) (q : IntervalGluingData β) (s : SignedEndpointPair α) :
    (p.sum q).CanGlue (s.inl β) ↔ p.CanGlue s := by simp [CanGlue, SignedEndpointPair.inl]

@[simp] theorem sum_can_inr (p : IntervalGluingData α) (q : IntervalGluingData β) (s : SignedEndpointPair β) :
    (p.sum q).CanGlue (s.inr α) ↔ q.CanGlue s := by simp [CanGlue, SignedEndpointPair.inr]

@[simp] theorem sum_extra_inl (p : IntervalGluingData α) (q : IntervalGluingData β) (s : SignedEndpointPair α) :
    (p.sum q).extra (s.inl β) = p.extra s := by simp [extra, SignedEndpointPair.inl]

@[simp] theorem sum_extra_inr (p : IntervalGluingData α) (q : IntervalGluingData β) (s : SignedEndpointPair β) :
    (p.sum q).extra (s.inr α) = q.extra s := by simp [extra, SignedEndpointPair.inr]

/-- Sewing a left seam commutes with taking a disjoint union. -/
theorem sew_inl (p : IntervalGluingData α) (q : IntervalGluingData β) (s : SignedEndpointPair α) :
    (p.sum q).sew (s.inl β) = (p.sew s).sum q := by
  apply IntervalGluingData.ext
  · funext x
    cases x with
    | inl x =>
      by_cases ha : s.Away x <;> by_cases hl : p.mate x = s.leftEndpoint <;>
        by_cases hr : p.mate x = s.rightEndpoint <;> simp_all [sew]
    | inr x => simp [sew]
  · funext x
    cases x <;> simp [sew, sum, SignedEndpointPair.inl, SignedEndpointPair.Away]
  · simp [sew, mul_assoc, mul_left_comm, mul_comm]

/-- Sewing a right seam commutes with taking a disjoint union. -/
theorem sew_inr (p : IntervalGluingData α) (q : IntervalGluingData β) (s : SignedEndpointPair β) :
    (p.sum q).sew (s.inr α) = p.sum (q.sew s) := by
  apply IntervalGluingData.ext
  · funext x
    cases x with
    | inl x => simp [sew]
    | inr x =>
      by_cases ha : s.Away x <;> by_cases hl : q.mate x = s.leftEndpoint <;>
        by_cases hr : q.mate x = s.rightEndpoint <;> simp_all [sew]
  · funext x
    cases x <;> simp [sew, sum, SignedEndpointPair.inr, SignedEndpointPair.Away]
  · simp [sew, mul_assoc]

/-- Independent signed changes of endpoint labels respect disjoint union. -/
theorem transport_pair (p : IntervalGluingData α) (q : IntervalGluingData β) (f : Signed α γ) (g : Signed β δ) :
    (p.sum q).transport (Signed.pair f g) = (p.transport f).sum (q.transport g) := by
  apply IntervalGluingData.ext
  · funext x
    cases x <;> simp [transport, sum, Signed.pair]
  · funext x
    cases x <;> simp [transport, sum, Signed.pair]
  · rfl

/-- Reparenthesizing endpoints reparenthesizes the disjoint union. -/
theorem transport_assoc (p : IntervalGluingData α) (q : IntervalGluingData β) (r : IntervalGluingData γ) :
    ((p.sum q).sum r).transport (Signed.assoc α β γ) = p.sum (q.sum r) := by
  apply IntervalGluingData.ext
  · funext x
    rcases x with x | x | x <;> simp [transport, sum, Signed.assoc, Signed.withPositiveSigns]
  · funext x
    rcases x with x | x | x <;> simp [transport, sum, Signed.assoc, Signed.withPositiveSigns]
  · exact mul_assoc _ _ _

/-- Inverse reparenthesizing respects the disjoint union. -/
theorem transport_reassoc (p : IntervalGluingData α) (q : IntervalGluingData β) (r : IntervalGluingData γ) :
    (p.sum (q.sum r)).transport (Signed.reassoc α β γ) = (p.sum q).sum r := by
  apply IntervalGluingData.ext
  · funext x
    rcases x with (x | x) | x <;> simp [transport, sum, Signed.reassoc, Signed.withPositiveSigns]
  · funext x
    rcases x with (x | x) | x <;> simp [transport, sum, Signed.reassoc, Signed.withPositiveSigns]
  · exact (mul_assoc _ _ _).symm

/-- Ordinary sum exchange exchanges the two diagram components. -/
theorem transport_swap (p : IntervalGluingData α) (q : IntervalGluingData β) :
    (p.sum q).transport (Signed.swap α β) = q.sum p := by
  apply IntervalGluingData.ext
  · funext x
    cases x <;> simp [transport, sum, Signed.swap, Signed.withPositiveSigns]
  · funext x
    cases x <;> simp [transport, sum, Signed.swap, Signed.withPositiveSigns]
  · exact mul_comm _ _

end IntervalGluingData
end Wormholes.PinPair
