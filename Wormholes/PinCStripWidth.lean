module

public import Wormholes.PinCTimeReflection

/-!
# Comparing time coordinates on nested open strips

The inclusion of a smaller strip into a larger one leaves the real
time coordinate unchanged. Its inverse is defined on the smaller
open interval in the larger strip. Reflection commutes with inclusion.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC

open Set

variable {b d e : ℝ}

/-- Regard a time in the smaller strip as a time in the wider one. -/
def widen (h : b ≤ d) (t : Times b) : Times d :=
  ⟨t.val, (neg_le_neg h).trans_lt t.property.1, t.property.2.trans_le h⟩

theorem widen_val (h : b ≤ d) (t : Times b) : (widen h t).val = t.val := rfl

theorem continuous_widen (h : b ≤ d) : Continuous (widen h) :=
  continuous_subtype_val.subtype_mk _

theorem widen_zero (h : b ≤ d) (hb : 0 < b) (hd : 0 < d) :
    widen h (zeroTime hb) = zeroTime hd := rfl

theorem widen_reverse (h : b ≤ d) (t : Times b) :
    widen h (Tube.negateTime b t) = Tube.negateTime d (widen h t) := rfl

theorem widen_trans (h : b ≤ d) (k : d ≤ e) (t : Times b) :
    widen k (widen h t) = widen (h.trans k) t := rfl

theorem widen_realTime (h : b ≤ d) (hb : 0 < b) (hd : 0 < d)
    {s : ℝ} (hs : s ∈ Ioo (-b) b) :
    widen h (realTime hb s) = realTime hd s := by
  rw [realTime, dite_eq_left hs]
  exact (realTime_val hd (widen h ⟨s,hs⟩)).symm

/-- The open inclusion and its partial inverse on the image. -/
def widenChart (h : b ≤ d) (hb : 0 < b) : OpenPartialHomeomorph (Times b) (Times d) where
  toFun := widen h
  invFun t := realTime hb t.val
  source := univ
  target := {t | t.val ∈ Ioo (-b) b}
  map_source' t _ := t.property
  map_target' _ _ := mem_univ _
  left_inv' t _ := realTime_val hb t
  right_inv' t ht :=
    (widen_realTime h hb (hb.trans_le h) ht).trans (realTime_val (hb.trans_le h) t)
  open_source := isOpen_univ
  open_target := isOpen_Ioo.preimage continuous_subtype_val
  continuousOn_toFun := (continuous_widen h).continuousOn
  continuousOn_invFun := by
    intro t ht
    have hc : ContinuousAt (realTime hb) t.val :=
      tendsto_subtype_rng.mpr (realTime_deriv hb ht).continuousAt
    exact (hc.comp continuous_subtype_val.continuousAt).continuousWithinAt

theorem widenChart_source (h : b ≤ d) (hb : 0 < b) :
    (widenChart h hb).source = univ := rfl

theorem widenChart_target (h : b ≤ d) (hb : 0 < b) :
    (widenChart h hb).target = {t | t.val ∈ Ioo (-b) b} := rfl

theorem widenChart_apply (h : b ≤ d) (hb : 0 < b) (t : Times b) :
    widenChart h hb t = widen h t := rfl

theorem widenChart_symm_apply (h : b ≤ d) (hb : 0 < b) (t : Times d) :
    (widenChart h hb).symm t = realTime hb t.val := rfl

theorem widenChart_symm_widen (h : b ≤ d) (hb : 0 < b) (t : Times b) :
    (widenChart h hb).symm (widen h t) = t := realTime_val hb t

theorem widen_widenChart_symm (h : b ≤ d) (hb : 0 < b) (t : Times d)
    (ht : t.val ∈ Ioo (-b) b) : widen h ((widenChart h hb).symm t) = t :=
  (widenChart h hb).right_inv ht

end Wormholes.PinPlus.PinC
