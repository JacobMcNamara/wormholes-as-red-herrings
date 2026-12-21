module

public import Wormholes.SourceLocalProduct

/-!
# Additivity of the extension without a global commutativity assumption
-/

@[expose] public noncomputable section

namespace Wormholes.Source

open Filter Set
open scoped Topology

universe u
variable {α : Type u} {s t : ℝ}


namespace LocalProduct
variable (a : LocalProduct α)

theorem value_congr (hs : 0 < s) (ht : 0 < t) (e : s = t) :
    a.value s hs = a.value t ht := by subst t; rfl

private theorem square_mul (x y : α) (h : a.mul y x = a.mul x y) :
    a.mul (a.mul x y) (a.mul x y) = a.mul (a.mul x x) (a.mul y y) := by
  rw [a.assoc,← a.assoc y,h,a.assoc,a.assoc]

theorem add (hs : 0 < s) (ht : 0 < t) :
    a.value (s+t) (add_pos hs ht) = a.mul (a.value s hs) (a.value t ht) := by
  let P (w : ℝ) := ∀ x y, x+y = w → ∀ (hx : 0 < x) (hy : 0 < y),
    a.value (x+y) (add_pos hx hy) = a.mul (a.value x hx) (a.value y hy)
  have small : ∀ᶠ w in 𝓝[>] (0 : ℝ), P w := by
    filter_upwards [a.small] with w hw
    rintro x y rfl hx hy
    have h₁ := a.mono hw hx (le_add_of_nonneg_right hy.le)
    have h₂ := a.mono hw hy (le_add_of_nonneg_left hx.le)
    rw [a.agrees _ hw,a.agrees _ h₁,a.agrees _ h₂,a.append h₁ h₂ hw]
  have step (w : ℝ) (_hw : 0 < w) (ih : P (w/2)) : P w := by
    rintro x y rfl hx hy
    have hp := half_pos hx
    have hq := half_pos hy
    have eq₁ := ih _ _ (add_div x y 2).symm hp hq
    have eq₂ := ih _ _ ((add_comm (y/2) (x/2)).trans (add_div x y 2).symm) hq hp
    have comm := eq₂.symm.trans ((a.value_congr _ _ (add_comm _ _)).trans eq₁)
    have h := (a.value_congr (half_pos (add_pos hx hy)) _ (add_div x y 2)).trans eq₁
    rw [a.double (add_pos hx hy),h,a.square_mul _ _ comm,← a.double hx,← a.double hy]
  exact induction_half P small step (s+t) (add_pos hs ht) s t rfl hs ht

theorem of_local (P : ℝ → α → Prop)
    (start : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ h : a.valid t, P t (a.part t h))
    (step : ∀ t, 0 < t → ∀ x, P (t/2) x → P t (a.mul x x))
    (ht : 0 < t) : P t (a.value t ht) := by
  have h : ∀ᶠ v in 𝓝[>] (0 : ℝ), ∀ hv : 0 < v, P v (a.value v hv) := by
    filter_upwards [a.small,start] with v hv h'
    intro hp
    rw [a.agrees hp hv]
    exact h' hv
  refine induction_half (fun v => ∀ hv : 0 < v, P v (a.value v hv)) h ?_ t ht ht
  intro v hv ih hp
  rw [a.double hp]
  exact step v hv _ (ih (half_pos hv))

end LocalProduct
end Wormholes.Source
