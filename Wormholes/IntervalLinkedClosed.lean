module

public import Wormholes.IntervalGluingData

/-!
# Closed components from two linked seams

When two disjoint seams are linked by an existing interval, either order
of sewing produces the same signed closed components.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalGluingData

open scoped Classical

variable {α : Type*}

/-- Sewing separated seams linked by an existing interval preserves the
same closed components in either order. -/
theorem sew_linked_closed {p : IntervalGluingData α} {s t : SignedEndpointPair α}
    (h : p.Valid) (hs : p.CanGlue s) (ht : p.CanGlue t) (hd : s.Sep t)
    (hl : p.mate s.rightEndpoint = t.leftEndpoint) :
    ((p.sew s).sew t).closed = ((p.sew t).sew s).closed := by
  have hb : p.mate t.leftEndpoint = s.rightEndpoint := h.symm hl
  have hsl : p.mate s.leftEndpoint ≠ s.rightEndpoint := by
    intro he
    exact hd.1.1 (hl.symm.trans (h.symm he))
  have hst : p.mate s.leftEndpoint ≠ t.leftEndpoint := by
    intro he
    exact hs.1 (h.inj (he.trans hl.symm))
  have htr : p.mate t.rightEndpoint ≠ s.rightEndpoint := by
    intro he
    exact ht.1 ((h.symm he).symm.trans hl).symm
  by_cases hc : p.mate s.leftEndpoint = t.rightEndpoint
  · have hc' : p.mate t.rightEndpoint = s.leftEndpoint := h.symm hc
    simp only [sew, extra]
    simp [SignedEndpointPair.Away,
      hd.1.1, hd.1.2, hd.2.1, hd.2.2, hd.symm.1.1, hd.symm.1.2,
      hd.symm.2.1, hd.symm.2.2, hb, hl, hc, hc', hs.1.symm, ht.1.symm]
    congr 2
    ac_rfl
  · have hc' : p.mate t.rightEndpoint ≠ s.leftEndpoint := by
      intro he
      exact hc (h.symm he)
    simp [sew, extra, SignedEndpointPair.Away, hsl, hd.1.1, hd.1.2,
      hd.2.1, hd.2.2, hd.symm.1.1, hd.symm.1.2, hd.symm.2.1,
      hd.symm.2.2, hb, hl, hc, hc', hst, htr, hs.1.symm]

end Wormholes.PinPair.IntervalGluingData
