module

public import Wormholes.SmoothGaugeOnUnion
public import Wormholes.SmoothArcComponent

/-! # Gluing arc gauges by agreement on their two endpoint fibers -/

public section

namespace Wormholes.SmoothOne.ChartArc

open Set Topology PinPoint.Stable

variable {M E H : Type*} [TopologicalSpace M] [T2Space M]
  [TopologicalSpace E] [TopologicalSpace H] [MulAction FrameLifts E] [MulAction FrameLifts H]
  {π : E → M} {ρ : H → M} {frameAxes₁ : FrameAxes E} {frameAxes₂ : FrameAxes H}
  (hp : IsQuotientCoveringMap π FrameLifts)

include hp in
theorem gauge_union (a b : ChartArc M) (hab : a.right = b.left) (hba : b.right = a.left)
    (hi : range a.path ∩ range b.path = {a.left, a.right})
    (g : GaugeOn π ρ frameAxes₁ frameAxes₂ (range a.path)) (g' : GaugeOn π ρ frameAxes₁ frameAxes₂
      (range b.path))
    (s : π ⁻¹' {a.left}) (t : π ⁻¹' {a.right})
    (hs : ∀ hsA hsB, g.map ⟨s.val, hsA⟩ = g'.map ⟨s.val, hsB⟩)
    (ht : ∀ htA htB, g.map ⟨t.val, htA⟩ = g'.map ⟨t.val, htB⟩) :
    Nonempty (GaugeOn π ρ frameAxes₁ frameAxes₂ (range a.path ∪ range b.path)) := by
  have hsA : π s.val ∈ range a.path := by
    rw [s.property]
    exact ⟨_, rfl⟩
  have hsB : π s.val ∈ range b.path := by
    rw [s.property, ← hba]
    exact ⟨_, rfl⟩
  have htA : π t.val ∈ range a.path := by
    rw [t.property]
    exact ⟨_, rfl⟩
  have htB : π t.val ∈ range b.path := by
    rw [t.property, hab]
    exact ⟨_, rfl⟩
  have hagree (z : E) (hz : π z ∈ range a.path) (hz' : π z ∈ range b.path) :
      g.map ⟨z, hz⟩ = g'.map ⟨z, hz'⟩ := by
    have hx : π z ∈ ({a.left, a.right} : Set M) := hi ▸ And.intro hz hz'
    rcases hx with hx | hx
    · exact GaugeOn.ext_fiber hp g g' hsA hsB hz hz'
        (s.property.trans hx.symm) (hs hsA hsB)
    · exact GaugeOn.ext_fiber hp g g' htA htB hz hz'
        (t.property.trans hx.symm) (ht htA htB)
  obtain ⟨k, _, _⟩ := GaugeOn.exists_union hp a.range_closed b.range_closed g g' hagree
  exact ⟨k⟩

end Wormholes.SmoothOne.ChartArc
