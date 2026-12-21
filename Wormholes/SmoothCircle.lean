module

public import Wormholes.SmoothCircleInterval
public import Wormholes.SmoothCircleLoop
public import Wormholes.SmoothCircleQuotient

/-!
# An embedded two-arc circle is homeomorphic to the standard circle
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne.ChartArc

open Set

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- Two embedded interval arcs meeting precisely at their opposite endpoints
form a space homeomorphic to the standard additive circle. -/
def circleHomeomorph (a b : ChartArc M) (hab : a.right = b.left)
    (hba : b.right = a.left)
    (hi : Set.range a.path ∩ Set.range b.path = {a.left, a.right}) :
    (↥(Set.range a.path ∪ Set.range b.path)) ≃ₜ AddCircle (1 : ℝ) := by
  let p := a.unitArc
  let q := b.unitArc.cast hab hba.symm
  let γ := p.trans q
  have hq : Function.Injective q := b.unitArc_injective
  have hcross : Set.range p ∩ Set.range q ⊆ {a.left, a.right} := by
    simpa only [p, q, Path.cast_coe, unitArc_range] using hi.le
  have hγ : ∀ s t : unitInterval, γ s = γ t →
      s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) :=
    pathTrans_eq_cases p q a.unitArc_injective hq hcross
  have hr : Set.range γ = Set.range a.path ∪ Set.range b.path := by
    simp only [γ, p, q, Path.trans_range, Path.cast_coe, unitArc_range]
  exact (Homeomorph.setCongr hr.symm).trans (simpleLoopHomeomorph γ hγ)

end Wormholes.SmoothOne.ChartArc
