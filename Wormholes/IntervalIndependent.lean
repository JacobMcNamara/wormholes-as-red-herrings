module

public import Wormholes.IntervalGluingData

/-!
# Sewing independent seams

When no edge joins the two seams, their local modifications have disjoint
supports. Each operation also leaves the other's possible closed circle
unchanged, so the full diagrams commute under sewing.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalGluingData

open scoped Classical

variable {α : Type*}

/-- Neither edge incident to the first seam reaches the second seam. -/
def Independent (p : IntervalGluingData α) (s t : SignedEndpointPair α) : Prop :=
  t.Away (p.mate s.leftEndpoint) ∧ t.Away (p.mate s.rightEndpoint)

theorem Independent.symm {p : IntervalGluingData α} {s t : SignedEndpointPair α}
    (hi : p.Independent s t) (h : p.Valid) : p.Independent t s := by
  constructor
  · constructor
    · intro e
      exact hi.1.1 (h.symm e)
    · intro e
      exact hi.2.1 (h.symm e)
  · constructor
    · intro e
      exact hi.1.2 (h.symm e)
    · intro e
      exact hi.2.2 (h.symm e)

private theorem mate_unchanged (p : IntervalGluingData α) (s : SignedEndpointPair α) (x : α)
    (hx : s.Away x) (hm : s.Away (p.mate x)) : (p.sew s).mate x = p.mate x := by
  simp only [sew, hx, hm.1, hm.2, ↓reduceIte]

private theorem weight_unchanged (p : IntervalGluingData α) (s : SignedEndpointPair α) (x : α)
    (hx : s.Away x) (hm : s.Away (p.mate x)) : (p.sew s).weight x = p.weight x := by
  simp only [sew, hx, hm.1, hm.2, ↓reduceIte]

private theorem independent_fields {p : IntervalGluingData α} {s t : SignedEndpointPair α}
    (h : p.Valid) (hd : s.Sep t) (hi : p.Independent s t) (x : α) :
    ((p.sew s).sew t).mate x = ((p.sew t).sew s).mate x ∧
      ((p.sew s).sew t).weight x = ((p.sew t).sew s).weight x := by
  have hi' := hi.symm h
  have hd' := hd.symm
  simp only [Independent, SignedEndpointPair.Sep, SignedEndpointPair.Away] at hi hi' hd hd'
  by_cases hsl : x = s.leftEndpoint
  · subst x
    simp [sew, SignedEndpointPair.Away, *]
  by_cases hsr : x = s.rightEndpoint
  · subst x
    simp [sew, SignedEndpointPair.Away, *]
  by_cases htl : x = t.leftEndpoint
  · subst x
    simp [sew, SignedEndpointPair.Away, *]
  by_cases htr : x = t.rightEndpoint
  · subst x
    simp [sew, SignedEndpointPair.Away, *]
  by_cases hmsl : p.mate x = s.leftEndpoint
  · simp [sew, SignedEndpointPair.Away, *]
  by_cases hmsr : p.mate x = s.rightEndpoint
  · have hsrsl : s.rightEndpoint ≠ s.leftEndpoint := fun e => hmsl (hmsr.trans e)
    simp [sew, SignedEndpointPair.Away, *]
  by_cases hmtl : p.mate x = t.leftEndpoint
  · simp [sew, SignedEndpointPair.Away, *]
  by_cases hmtr : p.mate x = t.rightEndpoint
  · have htrtl : t.rightEndpoint ≠ t.leftEndpoint := fun e => hmtl (hmtr.trans e)
    simp [sew, SignedEndpointPair.Away, *]
  simp [sew, SignedEndpointPair.Away, *]

/-- Independent, separated seams commute on mates, weights, and closed
components. The admissibility assumptions `CanGlue` are not needed here. -/
theorem sew_independent {p : IntervalGluingData α} {s t : SignedEndpointPair α}
    (h : p.Valid) (hd : s.Sep t) (hi : p.Independent s t) :
    (p.sew s).sew t = (p.sew t).sew s := by
  have hi' := hi.symm h
  have hs : (p.sew t).extra s = p.extra s := by
    unfold extra
    rw [mate_unchanged p t s.leftEndpoint hd.symm.1 hi.1,
      weight_unchanged p t s.rightEndpoint hd.symm.2 hi.2]
  have ht : (p.sew s).extra t = p.extra t := by
    unfold extra
    rw [mate_unchanged p s t.leftEndpoint hd.1 hi'.1,
      weight_unchanged p s t.rightEndpoint hd.2 hi'.2]
  apply IntervalGluingData.ext
  · funext x
    exact (independent_fields h hd hi x).1
  · funext x
    exact (independent_fields h hd hi x).2
  · change (p.closed * p.extra s) * (p.sew s).extra t =
      (p.closed * p.extra t) * (p.sew t).extra s
    rw [ht, hs]
    ac_rfl

end Wormholes.PinPair.IntervalGluingData
