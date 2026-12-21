module

public import Wormholes.SmoothFrameTransport

/-! # Constant families of principal frame coverings -/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Topology PinPoint.Stable

/-- Leave the parameter unchanged and act on the lifted frame. -/
@[instance_reducible] def constantAction (T E : Type*) [MulAction FrameLifts E] : MulAction FrameLifts (T × E) where
  smul q z := (z.1, q • z.2)
  one_smul z := Prod.ext rfl (one_smul FrameLifts z.2)
  mul_smul q r z := Prod.ext rfl (mul_smul q r z.2)

@[simp] theorem constantAction_smul {T E : Type*} [MulAction FrameLifts E] (q : FrameLifts) (z : T × E) :
    letI := constantAction T E
    q • z = (z.1, q • z.2) := rfl

variable {E M : Type*} [TopologicalSpace E] [TopologicalSpace M]
    [MulAction FrameLifts E] {π : E → M}

/-- Product with an arbitrary parameter space preserves the principal covering.
Separating neighborhoods pull back from the second coordinate. -/
theorem constant_cover (T : Type*) [TopologicalSpace T] (hp : IsQuotientCoveringMap π FrameLifts) :
    letI := constantAction T E
    IsQuotientCoveringMap (Prod.map (id : T → T) π) FrameLifts := by
  let := constantAction T E
  refine
    { toIsQuotientMap := (IsOpenQuotientMap.id.prodMap hp.isOpenQuotientMap).isQuotientMap
      continuous_const_smul := fun q => continuous_id.prodMap (hp.continuous_const_smul q)
      apply_eq_iff_mem_orbit := ?_
      disjoint := ?_ }
  · intro u v
    constructor
    · intro h
      obtain ⟨q, hq⟩ := hp.apply_eq_iff_mem_orbit.mp (show π u.2 = π v.2 from congrArg Prod.snd h)
      exact ⟨q, Prod.ext (congrArg Prod.fst h).symm hq⟩
    · rintro ⟨q, rfl⟩
      exact Prod.ext rfl (hp.map_smul q)
  · intro z
    obtain ⟨U, hu, hd⟩ := hp.disjoint z.2
    refine ⟨Prod.snd ⁻¹' U, continuous_snd.continuousAt.preimage_mem_nhds hu, ?_⟩
    rintro q ⟨_, ⟨y, hy, rfl⟩, hqy⟩
    exact hd q ⟨_, ⟨y.2, hy, rfl⟩, hqy⟩

/-- The marked axis directions in a constant family are those of each frame. -/
def FrameAxes.constant (T : Type*) [TopologicalSpace T] (frameAxes : FrameAxes E) :
    letI := constantAction T E
    FrameAxes (T × E) := by
  letI := constantAction T E
  exact
    { axis := fun z => frameAxes.axis z.2
      cont := frameAxes.cont.comp continuous_snd
      equiv := fun q z => frameAxes.equiv q z.2 }

@[simp] theorem FrameAxes.constant_axis (T : Type*) [TopologicalSpace T] (frameAxes : FrameAxes E)
    (z : T × E) :
    letI := constantAction T E
    (frameAxes.constant T).axis z = frameAxes.axis z.2 := rfl

end Wormholes.SmoothOne
