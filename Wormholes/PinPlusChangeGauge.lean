module

public import Wormholes.PinPlusGaugeEquiv

/-!
# Changing the local gauges of a principal bundle atlas

When the coordinate in chart i is multiplied on the left by uᵢ, the
transition to chart j acquires uⱼ on the left and uᵢ⁻¹ on the right.
The gauge equation then follows from the new transition functions.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.Cocycle

open Set

variable {ChartIndex M G : Type*} [Group G] {cover : ChartIndex → Set M} (cocycle : Cocycle cover G)
  (u : ChartIndex → M → G)

def changeGauge : Cocycle cover G where
  get i j x hx := u j x * cocycle.get i j x hx * (u i x)⁻¹
  self i x hx := by rw [cocycle.self i x hx, mul_one, mul_inv_cancel]
  comp i j k x hi hj hk := by
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel_right, mul_assoc (u k x),
      cocycle.comp i j k x hi hj hk]

theorem changeGauge_transition (i j : ChartIndex) (x : M) (hx : x ∈ cover i ∩ cover j) :
    (cocycle.changeGauge u).transition i j x = u j x * cocycle.transition i j x * (u i x)⁻¹ := by
  rw [(cocycle.changeGauge u).transition_eq i j x hx, cocycle.transition_eq i j x hx]
  rfl

theorem changeGauge_intertwine (i j : ChartIndex) (x : M) (hx : x ∈ cover i ∩ cover j) :
    (cocycle.changeGauge u).transition i j x * u i x = u j x * cocycle.transition i j x := by
  rw [cocycle.changeGauge_transition u i j x hx, inv_mul_cancel_right]

theorem transition_of_notMem (i j : ChartIndex) (x : M) (hx : x ∉ cover i ∩ cover j) :
    cocycle.transition i j x = 1 := by
  rw [transition, dite_eq_right hx]

theorem continuous_changeGauge [TopologicalSpace M] [TopologicalSpace G] [IsTopologicalGroup G]
    (ha : ∀ i j, ContinuousOn (cocycle.transition i j) (cover i ∩ cover j))
    (hu : ∀ i, ContinuousOn (u i) (cover i)) (i j : ChartIndex) :
    ContinuousOn ((cocycle.changeGauge u).transition i j) (cover i ∩ cover j) := by
  have hi := (hu i).mono (inter_subset_left (t := cover j))
  have hj := (hu j).mono (inter_subset_right (s := cover i))
  exact ((hj.mul (ha i j)).mul hi.inv).congr (cocycle.changeGauge_transition u i j)

end Wormholes.PinPlus.Cocycle
