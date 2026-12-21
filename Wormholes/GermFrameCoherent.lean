module

public import Wormholes.GermFrameGerm

/-!
# Coherence of frame germs on neighborhoods

The composition rule based at one point implies the rule at all nearby
points by cancellation. The same cancellation transports a matching
equation to nearby points. Neither argument requires a continuous choice
of coordinates.
-/

@[expose] public section

namespace Wormholes.Spatial.Germ.FrameGerm

open Filter
open scoped Topology

universe u w

variable {G : Type w} [Group G] {X : Type u} [TopologicalSpace X]
  {c d : X → X → G} {a : X → G} {x : X}

theorem Coherent.eventually (h : Coherent c x) : ∀ᶠ y in 𝓝 x, Coherent c y := by
  filter_upwards [h.2, h.2.eventually_nhds] with y hy hnear
  constructor
  · exact mul_right_cancel (hy.self_of_nhds.trans (one_mul (c x y)).symm)
  · filter_upwards [hy, hy.eventually_nhds, hnear] with z hz hzy hzx
    filter_upwards [hzy, hzx] with t hty htx
    apply mul_right_cancel (b := c x y)
    rw [mul_assoc, hz, htx, hty]

theorem Matches.eventually (h : Matches c d a x) (hc : Coherent c x) (hd : Coherent d x) :
    ∀ᶠ y in 𝓝 x, Matches c d a y := by
  filter_upwards [h, Filter.Eventually.eventually_nhds h, hc.2, hd.2] with y hy hy' hcy hdy
  filter_upwards [hy', hcy, hdy] with z hz hcz hdz
  apply mul_right_cancel (b := c x y)
  rw [mul_assoc, ← hy, ← mul_assoc, hdz, hz, mul_assoc, hcz]

theorem Coherent.congr (h : Coherent c x) (e : ∀ᶠ y in 𝓝 x, Rows c d y) :
    Coherent d x := by
  have ex : c x =ᶠ[𝓝 x] d x := e.self_of_nhds
  refine ⟨ex.self_of_nhds.symm.trans h.1, ?_⟩
  filter_upwards [h.2, e, ex, ex.eventually_nhds] with y hy ey hxy hnear
  filter_upwards [hy, ey, hnear] with z hz ez hxz
  rw [← ez, ← hxy, ← hxz, hz]

theorem Coherent.reframe (h : Coherent c x) (b : X → G) :
    Coherent (fun y z => b z * c y z * (b y)⁻¹) x := by
  refine ⟨by simp only [h.1, mul_one, mul_inv_cancel], ?_⟩
  filter_upwards [h.2] with y hy
  filter_upwards [hy] with z hz
  simp only [mul_assoc, inv_mul_cancel_left]
  rw [← mul_assoc (c y z), hz]

end Wormholes.Spatial.Germ.FrameGerm
