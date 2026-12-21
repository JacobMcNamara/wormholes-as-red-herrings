module

public import Wormholes.GermFrameAndGaugeCovers

/-!
# Detecting changes of frame and covering data

For an étale auxiliary field it is enough to test its action over the
slice, provided the frame germ is known. The full base germ is recovered
from the frame projection.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.FrameAndGaugeCovers

open Filter
open scoped Topology

universe u v b g
open CategoryTheory

variable {V : Type*} {X Y : FrameAndGaugeCovers.{u,v,b,g} V}
  (ho : IsOpenMap X.frameProj.proj)
  (hs : ∀ x ∈ X.space.slice, ∃ y ∈ X.frame.cover.base.slice, X.frameProj.proj y = x)

include ho hs

theorem space_eq_of_frame {f h : X ⟶ Y} (hm : f.frame = h.frame) : f.space = h.space := by
  have hf := f.frameLift
  rw [hm] at hf
  exact hf.base_unique h.frameLift ho hs

theorem eq_iff_frame_onSlice (hl : IsLocallyInjective Y.gaugeProj.proj) {f h : X ⟶ Y} :
    f = h ↔ f.frame = h.frame ∧ f.gauge.onSlice = h.gauge.onSlice := by
  refine ⟨fun e => by subst h; exact ⟨rfl, rfl⟩, fun ⟨hm, hw⟩ => ?_⟩
  have he := space_eq_of_frame ho hs hm
  have hf := f.gaugeLift
  rw [he] at hf
  exact Change.ext hm he ((hf.eq_iff_onSlice h.gaugeLift hl).mpr hw)

theorem eq_ident_iff_frame_onSlice (hl : IsLocallyInjective X.gaugeProj.proj) (f : X ⟶ X) :
    f = 𝟙 X ↔ f.frame = 𝟙 X.frame ∧ f.gauge.FixesSlice := by
  rw [eq_iff_frame_onSlice ho hs hl]
  change f.frame = 𝟙 X.frame ∧ f.gauge.onSlice = (Arrow.refl X.gauge.slice).onSlice ↔ _
  rw [Arrow.onSlice_refl]
  rfl

end Wormholes.Spatial.Germ.FrameAndGaugeCovers
