module

public import Mathlib
public import Wormholes.KetContraction

/-!
# Crossed tensor matrix coefficients and ket contractions

The crossing equations in this file are ordinary swaps. No super sign is
silently omitted: graded applications must supply the appropriate signed
crossing separately. The result extends from pure tensors by their dense
linear span, without a finite-dimensionality hypothesis.
-/

@[expose] public noncomputable section

namespace Wormholes

variable {H K E W W' : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℂ W']

/-- The matrix coefficient of the crossing when its first ket is pure. -/
theorem inner_cross_pure_left
    (pure : H →L[ℂ] K →L[ℂ] E)
    (hpure : ∀ a b c d, inner ℂ (pure a b) (pure c d) = inner ℂ a c * inner ℂ b d)
    (hdense : (Submodule.span ℂ {pure a b | (a : H) (b : K)}).topologicalClosure = ⊤)
    (outer : H →L[ℂ] E →L[ℂ] W)
    (houter : ∀ x w y v, inner ℂ (outer x w) (outer y v) = inner ℂ x y * inner ℂ w v)
    (cross : W →L[ℂ] W)
    (hcross : ∀ y a b, cross (outer y (pure a b)) = outer a (pure y b))
    (a : H) (b : K) (x y : H) (v : E) :
    inner ℂ (outer x (pure a b)) (cross (outer y v)) =
      inner ℂ a y * inner ℂ (pure x b) v := by
  have hmap :
      (innerSL ℂ (outer x (pure a b))).comp (cross.comp (outer y)) =
        (inner ℂ a y) • innerSL ℂ (pure x b) := by
    apply ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr hdense)
    rintro _ ⟨c, d, rfl⟩
    change inner ℂ (outer x (pure a b)) (cross (outer y (pure c d))) =
      inner ℂ a y * inner ℂ (pure x b) (pure c d)
    rw [hcross, houter, hpure, hpure]
    ring
  exact DFunLike.congr_fun hmap v

/-- The corresponding pure-ket coefficient when the outer factor is `K`. -/
theorem inner_cross_pure_right
    (pure : H →L[ℂ] K →L[ℂ] E)
    (hpure : ∀ a b c d, inner ℂ (pure a b) (pure c d) = inner ℂ a c * inner ℂ b d)
    (hdense : (Submodule.span ℂ {pure a b | (a : H) (b : K)}).topologicalClosure = ⊤)
    (other : K →L[ℂ] E →L[ℂ] W')
    (hother : ∀ x w y v, inner ℂ (other x w) (other y v) = inner ℂ x y * inner ℂ w v)
    (cross : W' →L[ℂ] W')
    (hcross : ∀ y a b, cross (other y (pure a b)) = other b (pure a y))
    (a : H) (b : K) (x y : K) (v : E) :
    inner ℂ (other x (pure a b)) (cross (other y v)) =
      inner ℂ b y * inner ℂ (pure a x) v := by
  have hmap :
      (innerSL ℂ (other x (pure a b))).comp (cross.comp (other y)) =
        (inner ℂ b y) • innerSL ℂ (pure a x) := by
    apply ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr hdense)
    rintro _ ⟨c, d, rfl⟩
    change inner ℂ (other x (pure a b)) (cross (other y (pure c d))) =
      inner ℂ b y * inner ℂ (pure a x) (pure c d)
    rw [hcross, hother, hpure, hpure]
    ring
  exact DFunLike.congr_fun hmap v

variable [CompleteSpace H] [CompleteSpace K] [CompleteSpace E]

omit [CompleteSpace H] in
/-- The ordinary crossing coefficient is the inner product of the two first
ket contractions, with the order fixed by the conjugate-linear first slot. -/
theorem inner_cross_eq_inner_ketJ
    (pure : H →L[ℂ] K →L[ℂ] E)
    (hpure : ∀ a b c d, inner ℂ (pure a b) (pure c d) = inner ℂ a c * inner ℂ b d)
    (hdense : (Submodule.span ℂ {pure a b | (a : H) (b : K)}).topologicalClosure = ⊤)
    (outer : H →L[ℂ] E →L[ℂ] W)
    (houter : ∀ x w y v, inner ℂ (outer x w) (outer y v) = inner ℂ x y * inner ℂ w v)
    (cross : W →L[ℂ] W)
    (hcross : ∀ y a b, cross (outer y (pure a b)) = outer a (pure y b))
    (x y : H) (w v : E) :
    inner ℂ (outer x w) (cross (outer y v)) =
      inner ℂ (ketJ pure w y) (ketJ pure v x) := by
  have hmap :
      (innerSL ℂ (cross (outer y v))).comp (outer x) =
        innerSL ℂ (pure y (ketJ pure v x)) := by
    apply ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr hdense)
    rintro _ ⟨a, b, rfl⟩
    change inner ℂ (cross (outer y v)) (outer x (pure a b)) =
      inner ℂ (pure y (ketJ pure v x)) (pure a b)
    have hp : inner ℂ (outer x (pure a b)) (cross (outer y v)) =
        inner ℂ (pure a b) (pure y (ketJ pure v x)) := by
      rw [hpure, inner_ketJ]
      exact inner_cross_pure_left pure hpure hdense outer houter cross hcross a b x y v
    simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) hp
  have hraw : inner ℂ (cross (outer y v)) (outer x w) =
      inner ℂ (pure y (ketJ pure v x)) w := DFunLike.congr_fun hmap w
  have hleft := congrArg (starRingEnd ℂ) hraw
  have hright := congrArg (starRingEnd ℂ) (inner_ketJ pure w y (ketJ pure v x))
  have hl : inner ℂ (outer x w) (cross (outer y v)) =
      inner ℂ w (pure y (ketJ pure v x)) := by
    simpa only [inner_conj_symm] using hleft
  have hr : inner ℂ (ketJ pure w y) (ketJ pure v x) =
      inner ℂ w (pure y (ketJ pure v x)) := by
    simpa only [inner_conj_symm] using hright
  exact hl.trans hr.symm

omit [CompleteSpace K] in
/-- The analogous crossing of the second tensor factors gives the second ket
contractions. This is again the ordinary crossing, without super signs. -/
theorem inner_cross_eq_inner_ketK
    (pure : H →L[ℂ] K →L[ℂ] E)
    (hpure : ∀ a b c d, inner ℂ (pure a b) (pure c d) = inner ℂ a c * inner ℂ b d)
    (hdense : (Submodule.span ℂ {pure a b | (a : H) (b : K)}).topologicalClosure = ⊤)
    (other : K →L[ℂ] E →L[ℂ] W')
    (hother : ∀ x w y v, inner ℂ (other x w) (other y v) = inner ℂ x y * inner ℂ w v)
    (cross : W' →L[ℂ] W')
    (hcross : ∀ y a b, cross (other y (pure a b)) = other b (pure a y))
    (x y : K) (w v : E) :
    inner ℂ (other x w) (cross (other y v)) =
      inner ℂ (ketK pure w y) (ketK pure v x) := by
  have hmap :
      (innerSL ℂ (cross (other y v))).comp (other x) =
        innerSL ℂ (pure (ketK pure v x) y) := by
    apply ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr hdense)
    rintro _ ⟨a, b, rfl⟩
    change inner ℂ (cross (other y v)) (other x (pure a b)) =
      inner ℂ (pure (ketK pure v x) y) (pure a b)
    have hp : inner ℂ (other x (pure a b)) (cross (other y v)) =
        inner ℂ (pure a b) (pure (ketK pure v x) y) := by
      rw [hpure, inner_ketK, mul_comm]
      exact inner_cross_pure_right pure hpure hdense other hother cross hcross a b x y v
    simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) hp
  have hraw : inner ℂ (cross (other y v)) (other x w) =
      inner ℂ (pure (ketK pure v x) y) w := DFunLike.congr_fun hmap w
  have hleft := congrArg (starRingEnd ℂ) hraw
  have hright := congrArg (starRingEnd ℂ) (inner_ketK pure w (ketK pure v x) y)
  have hl : inner ℂ (other x w) (cross (other y v)) =
      inner ℂ w (pure (ketK pure v x) y) := by
    simpa only [inner_conj_symm] using hleft
  have hr : inner ℂ (ketK pure w y) (ketK pure v x) =
      inner ℂ w (pure (ketK pure v x) y) := by
    simpa only [inner_conj_symm] using hright
  exact hl.trans hr.symm

end Wormholes
