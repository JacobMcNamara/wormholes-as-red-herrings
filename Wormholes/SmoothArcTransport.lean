module

public import Wormholes.SmoothArcTransportBase

/-! # Transport signs of embedded arcs, cuts, and reversed parametrizations -/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology

variable {E M : Type*} [TopologicalSpace E] [TopologicalSpace M]
  [MulAction ℤˣ E] {π : E → M} (hp : IsQuotientCoveringMap π ℤˣ)

/-- Endpoint casts only change the proof that a lift lies in the endpoint fiber. -/
theorem transportSign_cast {x y x' y' : M} (γ : Path x y)
    (hx : x' = x) (hy : y' = y) (s : π ⁻¹' {x'}) (t : π ⁻¹' {y'}) :
    transportSign hp (γ.cast hx hy) s t =
      transportSign hp γ ⟨s.val, s.property.trans hx⟩ ⟨t.val, t.property.trans hy⟩ := by
  subst x'
  subst y'
  rfl

namespace ChartArc

/-- Sign of the lift of an arc's canonical left-to-right traversal. -/
def sign (a : ChartArc M) (s : π ⁻¹' {a.left}) (t : π ⁻¹' {a.right}) : ℤˣ :=
  transportSign hp a.traverse s t

/-- Any path inside the arc with the same endpoints computes its sign. -/
theorem sign_eq_transport (a : ChartArc M) (γ : Path a.left a.right)
    (hγ : Set.range γ ⊆ Set.range a.path)
    (s : π ⁻¹' {a.left}) (t : π ⁻¹' {a.right}) :
    a.sign hp s t = transportSign hp γ s t :=
  transportSign_homotopic hp (a.paths_homotopic _ _ a.traverse_range hγ) s t

/-- The image of a restricted arc is contained in the original image. -/
theorem restrict_range (a : ChartArc M) (l r : ℝ)
    (hl : a.lo ≤ l) (hlr : l < r) (hr : r ≤ a.hi) :
    Set.range (a.restrict l r hl hlr hr).path ⊆ Set.range a.path := by
  rintro _ ⟨z, rfl⟩
  exact ⟨_, rfl⟩

/-- Cutting at an interior point multiplies the signs of the two pieces.
The lift over the cut is arbitrary and occurs in both factors. -/
theorem sign_cut (a : ChartArc M) (c : ℝ) (hc₀ : a.lo < c) (hc₁ : c < a.hi)
    (s : π ⁻¹' {a.left}) (v : π ⁻¹' {a.path ⟨c, hc₀.le, hc₁.le⟩})
    (t : π ⁻¹' {a.right}) :
    a.sign hp s t =
      (a.restrict a.lo c le_rfl hc₀ hc₁.le).sign hp s v *
      (a.restrict c a.hi hc₀.le hc₁ le_rfl).sign hp v t := by
  let l := a.restrict a.lo c le_rfl hc₀ hc₁.le
  let r := a.restrict c a.hi hc₀.le hc₁ le_rfl
  let γ : Path a.left (a.path ⟨c, hc₀.le, hc₁.le⟩) := l.traverse
  let δ : Path (a.path ⟨c, hc₀.le, hc₁.le⟩) a.right := r.traverse
  have hpath : Set.range (γ.trans δ) ⊆ Set.range a.path := by
    rw [Path.trans_range]
    exact Set.union_subset
      (l.traverse_range.trans (a.restrict_range _ _ _ _ _))
      (r.traverse_range.trans (a.restrict_range _ _ _ _ _))
  exact (a.sign_eq_transport hp (γ.trans δ) hpath s t).trans
    (transportSign_trans hp γ δ s v t)

/-- Reversing traversal and exchanging endpoint lifts preserves a double-cover sign. -/
theorem sign_reverse_path (a : ChartArc M)
    (s : π ⁻¹' {a.left}) (t : π ⁻¹' {a.right}) :
    transportSign hp a.traverse.symm t s = a.sign hp s t :=
  transportSign_reverse hp a.traverse s t

/-- Arcs with the same range and ordered endpoints have the same sign.
No compatibility between their interval parametrizations is required. -/
theorem sign_parametrize (a b : ChartArc M)
    (hrange : Set.range a.path = Set.range b.path)
    (hl : a.left = b.left) (hr : a.right = b.right)
    (s : π ⁻¹' {a.left}) (t : π ⁻¹' {a.right}) :
    a.sign hp s t =
      b.sign hp ⟨s.val, s.property.trans hl⟩ ⟨t.val, t.property.trans hr⟩ := by
  have hb : Set.range (b.traverse.cast hl hr) ⊆ Set.range a.path := by
    rw [Path.cast_coe, hrange]
    exact b.traverse_range
  exact (a.sign_eq_transport hp _ hb s t).trans
    (transportSign_cast hp b.traverse hl hr s t)

/-- The same-range result with opposite endpoint orders: a reversed arc
has the same double-cover sign when its lifts are exchanged. -/
theorem sign_reverse (a b : ChartArc M)
    (hrange : Set.range a.path = Set.range b.path)
    (hl : a.right = b.left) (hr : a.left = b.right)
    (s : π ⁻¹' {a.left}) (t : π ⁻¹' {a.right}) :
    b.sign hp ⟨t.val, t.property.trans hl⟩ ⟨s.val, s.property.trans hr⟩ =
      a.sign hp s t := by
  have ha : Set.range a.traverse.symm ⊆ Set.range a.path := by
    rw [Path.symm_range]
    exact a.traverse_range
  have hb : Set.range (b.traverse.cast hl hr) ⊆ Set.range a.path := by
    rw [Path.cast_coe, hrange]
    exact b.traverse_range
  calc
    b.sign hp ⟨t.val, t.property.trans hl⟩ ⟨s.val, s.property.trans hr⟩ =
        transportSign hp (b.traverse.cast hl hr) t s :=
      (transportSign_cast hp b.traverse hl hr t s).symm
    _ = transportSign hp a.traverse.symm t s :=
      transportSign_homotopic hp (a.paths_homotopic _ _ hb ha) t s
    _ = a.sign hp s t := a.sign_reverse_path hp s t

end ChartArc

end Wormholes.SmoothOne
