module

public import Wormholes.SmoothFrameTransport

/-!
# Quaternion frame transport on embedded arcs

The endpoint labels determine transport independently of the chosen
parametrization of an arc. A cut may use any one lift of its common point.
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne.ChartArc

open PinPoint.Stable

variable {E M : Type*} [TopologicalSpace E] [TopologicalSpace M]
  [MulAction FrameLifts E] {π : E → M} (hp : IsQuotientCoveringMap π FrameLifts)

def frame (a : ChartArc M) (s : π ⁻¹' {a.left}) (t : π ⁻¹' {a.right}) : FrameLifts :=
  frameTransport hp a.traverse s t

theorem frame_eq_transport (a : ChartArc M) (γ : Path a.left a.right)
    (hγ : Set.range γ ⊆ Set.range a.path)
    (s : π ⁻¹' {a.left}) (t : π ⁻¹' {a.right}) :
    a.frame hp s t = frameTransport hp γ s t :=
  frameTransport_homotopic hp (a.paths_homotopic _ _ a.traverse_range hγ) s t

theorem frame_project (a : ChartArc M) (s : π ⁻¹' {a.left}) (t : π ⁻¹' {a.right})
    (frameAxes : FrameAxes E) :
    project (a.frame hp s t) =
      ((frameAxes.axis s.val).1 ^^ (frameAxes.axis t.val).1, (frameAxes.axis s.val).2 ^^ (frameAxes.axis
        t.val).2) :=
  frameTransport_project hp a.traverse s t frameAxes

theorem frame_relabel (a : ChartArc M) (s : π ⁻¹' {a.left}) (t : π ⁻¹' {a.right}) (r u : FrameLifts) :
    a.frame hp (frameRelabel hp r s) (frameRelabel hp u t) = u * a.frame hp s t * r⁻¹ :=
  frameTransport_relabel hp a.traverse s t r u

/-- The two pieces may have been parametrized independently. -/
theorem frame_join (a b c : ChartArc M)
    (h : a.right = b.left) (hl : a.left = c.left) (hr : b.right = c.right)
    (hsub : Set.range a.path ∪ Set.range b.path ⊆ Set.range c.path)
    (s : π ⁻¹' {a.left}) (v : π ⁻¹' {a.right}) (t : π ⁻¹' {b.right}) :
    c.frame hp ⟨s.val, s.property.trans hl⟩ ⟨t.val, t.property.trans hr⟩ =
      b.frame hp ⟨v.val, v.property.trans h⟩ t * a.frame hp s v := by
  let δ := b.traverse.cast h rfl
  have hc : Set.range (c.traverse.cast hl hr) ⊆ Set.range c.path := by
    rw [Path.cast_coe]
    exact c.traverse_range
  have hab : Set.range (a.traverse.trans δ) ⊆ Set.range c.path := by
    rw [Path.trans_range]
    exact (Set.union_subset_union a.traverse_range b.traverse_range).trans hsub
  have hpath := c.paths_homotopic _ _ hc hab
  calc
    _ = frameTransport hp (c.traverse.cast hl hr) s t :=
      (frameTransport_cast hp c.traverse hl hr s t).symm
    _ = frameTransport hp (a.traverse.trans δ) s t := frameTransport_homotopic hp hpath s t
    _ = frameTransport hp δ v t * a.frame hp s v :=
      frameTransport_trans hp a.traverse δ s v t
    _ = _ := congrArg (· * a.frame hp s v) (frameTransport_cast hp b.traverse h rfl v t)

theorem frame_cut (a : ChartArc M) (c : ℝ) (hc₀ : a.lo < c) (hc₁ : c < a.hi)
    (s : π ⁻¹' {a.left}) (v : π ⁻¹' {a.path ⟨c, hc₀.le, hc₁.le⟩})
    (t : π ⁻¹' {a.right}) :
    a.frame hp s t =
      (a.restrict c a.hi hc₀.le hc₁ le_rfl).frame hp v t *
      (a.restrict a.lo c le_rfl hc₀ hc₁.le).frame hp s v := by
  refine frame_join hp (a.restrict a.lo c le_rfl hc₀ hc₁.le)
    (a.restrict c a.hi hc₀.le hc₁ le_rfl) a rfl rfl rfl ?_ s v t
  exact Set.union_subset (a.restrict_range _ _ _ _ _) (a.restrict_range _ _ _ _ _)

theorem frame_reverse_path (a : ChartArc M) (s : π ⁻¹' {a.left}) (t : π ⁻¹' {a.right}) :
    frameTransport hp a.traverse.symm t s = (a.frame hp s t)⁻¹ :=
  frameTransport_symm hp a.traverse s t

theorem frame_parametrize (a b : ChartArc M)
    (hrange : Set.range a.path = Set.range b.path)
    (hl : a.left = b.left) (hr : a.right = b.right)
    (s : π ⁻¹' {a.left}) (t : π ⁻¹' {a.right}) :
    a.frame hp s t =
      b.frame hp ⟨s.val, s.property.trans hl⟩ ⟨t.val, t.property.trans hr⟩ := by
  have hb : Set.range (b.traverse.cast hl hr) ⊆ Set.range a.path := by
    rw [Path.cast_coe, hrange]
    exact b.traverse_range
  exact (a.frame_eq_transport hp _ hb s t).trans
    (frameTransport_cast hp b.traverse hl hr s t)

theorem frame_reverse (a b : ChartArc M)
    (hrange : Set.range a.path = Set.range b.path)
    (hl : a.right = b.left) (hr : a.left = b.right)
    (s : π ⁻¹' {a.left}) (t : π ⁻¹' {a.right}) :
    b.frame hp ⟨t.val, t.property.trans hl⟩ ⟨s.val, s.property.trans hr⟩ =
      (a.frame hp s t)⁻¹ := by
  have ha : Set.range a.traverse.symm ⊆ Set.range a.path := by
    rw [Path.symm_range]
    exact a.traverse_range
  have hb : Set.range (b.traverse.cast hl hr) ⊆ Set.range a.path := by
    rw [Path.cast_coe, hrange]
    exact b.traverse_range
  calc
    _ = frameTransport hp (b.traverse.cast hl hr) t s :=
      (frameTransport_cast hp b.traverse hl hr t s).symm
    _ = frameTransport hp a.traverse.symm t s :=
      frameTransport_homotopic hp (a.paths_homotopic _ _ hb ha) t s
    _ = (a.frame hp s t)⁻¹ := a.frame_reverse_path hp s t

end Wormholes.SmoothOne.ChartArc
