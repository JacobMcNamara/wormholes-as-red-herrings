module

public import Wormholes.IntervalGluingData

/-!
# The surviving coordinates after sewing linked seams
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalGluingData

open scoped Classical

variable {α : Type*} {p : IntervalGluingData α} {s t : SignedEndpointPair α}

/-- Sewing two separated seams linked by one existing interval gives the
same surviving matching and directional weights in either order. -/
theorem sew_linked_coordinates (h : p.Valid) (hs : p.CanGlue s) (ht : p.CanGlue t)
    (hd : s.Sep t) (hl : p.mate s.rightEndpoint = t.leftEndpoint) (x : α) :
    ((p.sew s).sew t).mate x = ((p.sew t).sew s).mate x ∧
      ((p.sew s).sew t).weight x = ((p.sew t).sew s).weight x := by
  have hl' : p.mate t.leftEndpoint = s.rightEndpoint := h.symm hl
  have hsl_sr : p.mate s.leftEndpoint ≠ s.rightEndpoint := by
    intro he
    exact hd.1.1 (h.inj (hl'.trans he.symm))
  have hsl_tl : p.mate s.leftEndpoint ≠ t.leftEndpoint := by
    intro he
    exact hs.1 (h.inj (he.trans hl.symm))
  have htr_sr : p.mate t.rightEndpoint ≠ s.rightEndpoint := by
    intro he
    exact ht.1 (h.inj (hl'.trans he.symm))
  have htr_tl : p.mate t.rightEndpoint ≠ t.leftEndpoint := by
    intro he
    exact hd.2.2 (h.inj (he.trans hl.symm))
  rcases hs with ⟨hss, hsl, hsr⟩
  rcases ht with ⟨htt, htl, htr⟩
  rcases hd with ⟨⟨htlsl, htlsr⟩, htrsl, htrsr⟩
  have hsrl := hss.symm
  have htrl := htt.symm
  have hsltl := htlsl.symm
  have hsrtl := htlsr.symm
  have hsltr := htrsl.symm
  have hsrtr := htrsr.symm
  by_cases hxl : x = s.leftEndpoint
  · subst x
    simp [sew, SignedEndpointPair.Away, *]
  by_cases hxr : x = s.rightEndpoint
  · subst x
    simp [sew, SignedEndpointPair.Away, *]
  by_cases hxL : x = t.leftEndpoint
  · subst x
    simp [sew, SignedEndpointPair.Away, *]
  by_cases hxR : x = t.rightEndpoint
  · subst x
    simp [sew, SignedEndpointPair.Away, *]
  have hmxsr : p.mate x ≠ s.rightEndpoint := by
    intro he
    exact hxL (h.inj (he.trans hl'.symm))
  have hmxtl : p.mate x ≠ t.leftEndpoint := by
    intro he
    exact hxr (h.inj (he.trans hl.symm))
  by_cases hmxl : p.mate x = s.leftEndpoint
  · have htrsl' : p.mate t.rightEndpoint ≠ s.leftEndpoint := by
      intro he
      exact hxR (h.inj (hmxl.trans he.symm))
    simp [sew, SignedEndpointPair.Away, *, mul_assoc]
  by_cases hmxR : p.mate x = t.rightEndpoint
  · have hsltr : p.mate s.leftEndpoint ≠ t.rightEndpoint := by
      intro he
      exact hxl (h.inj (hmxR.trans he.symm))
    simp [sew, SignedEndpointPair.Away, *, mul_assoc]
  simp [sew, SignedEndpointPair.Away, *]

end Wormholes.PinPair.IntervalGluingData
