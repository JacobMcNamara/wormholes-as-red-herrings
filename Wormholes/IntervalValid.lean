module

public import Wormholes.IntervalGluingData

/-!
# Validity and surviving endpoints after sewing one seam
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalGluingData

open scoped Classical

variable {α : Type*} {p : IntervalGluingData α} {s t : SignedEndpointPair α}

/-- Exactly the two sewn endpoints are removed from the active matching. -/
theorem sew_active (h : p.Valid) (hs : p.CanGlue s) (x : α) :
    (p.sew s).mate x ≠ x ↔ s.Away x ∧ p.mate x ≠ x := by
  by_cases hx : s.Away x
  · by_cases hl : p.mate x = s.leftEndpoint
    · have hn : p.mate s.rightEndpoint ≠ x := by
        intro he
        have hh := congrArg p.mate he
        rw [h.inv s.rightEndpoint, hl] at hh
        exact hs.1 hh.symm
      simp [sew, hx, hl, hn, hx.1.symm]
    · by_cases hr : p.mate x = s.rightEndpoint
      · have hn : p.mate s.leftEndpoint ≠ x := by
          intro he
          have hh := congrArg p.mate he
          rw [h.inv s.leftEndpoint, hr] at hh
          exact hs.1 hh
        simp [sew, hx, hr, hs.1.symm, hn, hx.2.symm]
      · simp [sew, hx, hl, hr]
  · simp [sew, hx]

/-- A disjoint seam retains its two active endpoints. -/
theorem can_sew (h : p.Valid) (hs : p.CanGlue s) (ht : p.CanGlue t) (hd : s.Sep t) :
    (p.sew s).CanGlue t :=
  ⟨ht.1, (sew_active h hs t.leftEndpoint).mpr ⟨hd.1, ht.2.1⟩,
    (sew_active h hs t.rightEndpoint).mpr ⟨hd.2, ht.2.2⟩⟩

/-- If an unsewn point meets the left endpoint, the right partner is unsewn. -/
theorem right_partner_away (h : p.Valid) (hs : p.CanGlue s) {x : α}
    (hx : s.Away x) (hl : p.mate x = s.leftEndpoint) : s.Away (p.mate s.rightEndpoint) := by
  refine ⟨?_, hs.2.2⟩
  intro he
  have hh := h.inj (hl.trans he.symm)
  exact hx.2 hh

/-- If an unsewn point meets the right endpoint, the left partner is unsewn. -/
theorem left_partner_away (h : p.Valid) (hs : p.CanGlue s) {x : α}
    (hx : s.Away x) (hr : p.mate x = s.rightEndpoint) : s.Away (p.mate s.leftEndpoint) := by
  refine ⟨hs.2.1, ?_⟩
  intro he
  have hh := h.inj (hr.trans he.symm)
  exact hx.1 hh

/-- Sewing preserves the involution, inactive weights, and reverse-edge signs. -/
theorem Valid.sew (h : p.Valid) (hs : p.CanGlue s) : (p.sew s).Valid := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    by_cases hx : s.Away x
    · by_cases hl : p.mate x = s.leftEndpoint
      · have hy := right_partner_away h hs hx hl
        have hi := h.symm hl
        simp [IntervalGluingData.sew, hx, hl, hy, h.inv s.rightEndpoint, hs.1.symm, hi]
      · by_cases hr : p.mate x = s.rightEndpoint
        · have hy := left_partner_away h hs hx hr
          have hi := h.symm hr
          simp [IntervalGluingData.sew, hx, hr, hs.1.symm, hy, h.inv s.leftEndpoint, hi]
        · have hy : s.Away (p.mate x) := ⟨hl,hr⟩
          simp [IntervalGluingData.sew, hx, hl, hr, hy, h.inv x, hx.1, hx.2]
    · simp [IntervalGluingData.sew, hx]
  · intro x hf
    by_cases hx : s.Away x
    · have hi : p.mate x = x := by
        by_contra hn
        exact ((sew_active h hs x).mpr ⟨hx,hn⟩) hf
      simpa [IntervalGluingData.sew, hx, hi, hx.1, hx.2] using h.fixed x hi
    · simp [IntervalGluingData.sew, hx]
  · intro x ha
    obtain ⟨hx, hp⟩ := (sew_active h hs x).mp ha
    by_cases hl : p.mate x = s.leftEndpoint
    · have hy := right_partner_away h hs hx hl
      have hw := h.rev x hp
      rw [hl] at hw
      simp only [IntervalGluingData.sew, hx, ite_eq_left, hl, hy, h.inv s.rightEndpoint,
        ite_eq_right hs.1.symm]
      rw [h.rev s.rightEndpoint hs.2.2, hw]
      simp only [neg_mul, mul_neg, neg_neg]
      ac_rfl
    · by_cases hr : p.mate x = s.rightEndpoint
      · have hy := left_partner_away h hs hx hr
        have hw := h.rev x hp
        rw [hr] at hw
        simp only [IntervalGluingData.sew, hx, ite_eq_left, hr, ite_eq_right hs.1.symm, hy, h.inv s.leftEndpoint]
        rw [h.rev s.leftEndpoint hs.2.1, hw]
        simp only [neg_mul, mul_neg, neg_neg]
        ac_rfl
      · have hy : s.Away (p.mate x) := ⟨hl,hr⟩
        simpa [IntervalGluingData.sew, hx, hl, hr, hy, h.inv x, hx.1, hx.2] using h.rev x hp

end Wormholes.PinPair.IntervalGluingData
