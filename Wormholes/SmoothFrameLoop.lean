module

public import Wormholes.SmoothFrameLoopBase
public import Wormholes.SmoothLoopTransportSign
public import Wormholes.SmoothLoopTransportGlue

/-!
# Quaternion loop transport detects sections of a two-arc circle

Trivial transport is independent of the initial lift even when the deck
group is noncommutative. No axis data or scalar-holonomy hypothesis is used.
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology PinPoint.Stable

variable {E M : Type*} [TopologicalSpace E] [TopologicalSpace M]
  [MulAction FrameLifts E] {π : E → M} (hp : IsQuotientCoveringMap π FrameLifts)

/-- A section supplies a lift with the prescribed section values. -/
theorem frameTransport_section {S : Set M} (f : C(S, E))
    (hf : ∀ x, π (f x) = x.val) {x y : M} (γ : Path x y)
    (hγ : Set.range γ ⊆ S) (hx : x ∈ S) (hy : y ∈ S) :
    frameTransport hp γ ⟨f ⟨x, hx⟩, hf _⟩ ⟨f ⟨y, hy⟩, hf _⟩ = 1 := by
  let Γ : C(unitInterval, E) :=
    f.comp ⟨fun t => ⟨γ t, hγ ⟨t, rfl⟩⟩, γ.continuous.subtype_mk _⟩
  apply frameTransport_of_lift hp γ _ _ 1 Γ
  · exact funext fun t => hf ⟨γ t, hγ ⟨t, rfl⟩⟩
  · change f ⟨γ 0, _⟩ = f ⟨x, hx⟩
    congr 1
    exact Subtype.ext γ.source
  · change f ⟨γ 1, _⟩ = (1 : FrameLifts)⁻¹ • f ⟨y, hy⟩
    rw [inv_one, one_smul]
    congr 1
    exact Subtype.ext γ.target

/-- A section makes loop transport trivial for every initial lift. -/
theorem frameTransport_loop_eq_one_of_section {S : Set M} {x : M}
    (γ : Path x x) (hγ : Set.range γ ⊆ S) (hx : x ∈ S)
    (s : π ⁻¹' {x}) (h : HasSection π S) : frameTransport hp γ s s = 1 := by
  obtain ⟨f, hf⟩ := h
  let s₀ : π ⁻¹' {x} := ⟨f ⟨x, hx⟩, hf _⟩
  have h₀ : frameTransport hp γ s₀ s₀ = 1 := frameTransport_section hp f hf γ hγ hx hx
  obtain ⟨r, hr⟩ := hp.exists_toPermFiber_eq s₀ s
  change frameRelabel hp r s₀ = s at hr
  rw [← hr, frameTransport_relabel, h₀]
  simp

namespace ChartArc

variable [T2Space M]

/-- Trivial quaternion transport glues the two canonical arc lifts. -/
theorem hasSection_of_frameTransport_loop_eq_one (a b : ChartArc M)
    (hab : a.right = b.left) (hba : b.right = a.left)
    (hi : Set.range a.path ∩ Set.range b.path = {a.left, a.right})
    (s : π ⁻¹' {a.left})
    (h : frameTransport hp (a.loopPath b hab hba) s s = 1) :
    HasSection π (Set.range a.path ∪ Set.range b.path) := by
  let t : π ⁻¹' {a.right} := hp.isCoveringMap.monodromy (.mk a.traverse) s
  let tb : π ⁻¹' {b.left} := ⟨t.val, t.property.trans hab⟩
  let sb : π ⁻¹' {b.right} := ⟨s.val, s.property.trans hba.symm⟩
  have ha : frameTransport hp a.traverse s t = 1 := by
    rw [frameTransport_eq_iff, inv_one, frameRelabel_one]
  have hb : frameTransport hp b.traverse tb sb = 1 := by
    rw [loopPath, frameTransport_trans hp a.traverse _ s t s, ha, mul_one,
      frameTransport_cast] at h
    exact h
  let f := a.frameLift hp s
  let g := b.frameLift hp tb
  have hfg : ∀ x (hx : x ∈ Set.range a.path) (hy : x ∈ Set.range b.path),
      f ⟨x, hx⟩ = g ⟨x, hy⟩ := by
    intro x hx hy
    have hm : x ∈ ({a.left, a.right} : Set M) := hi ▸ ⟨hx, hy⟩
    rcases hm with hxl | hxr
    · subst x
      have hbpoint : (⟨a.left, hy⟩ : Set.range b.path) = ⟨b.right, ⟨_, rfl⟩⟩ :=
        Subtype.ext hba.symm
      change a.frameLift hp s _ = b.frameLift hp tb _
      rw [a.frameLift_left hp s, hbpoint, b.frameLift_right hp tb sb, hb, inv_one, one_smul]
    · have hxr : x = a.right := hxr
      subst x
      have hbpoint : (⟨a.right, hy⟩ : Set.range b.path) = ⟨b.left, ⟨_, rfl⟩⟩ :=
        Subtype.ext hab
      change a.frameLift hp s _ = b.frameLift hp tb _
      rw [a.frameLift_right hp s t, ha, inv_one, one_smul, hbpoint, b.frameLift_left hp tb]
  obtain ⟨F, hFa, hFb⟩ := exists_closed_union_lift a.range_closed b.range_closed f g hfg
  refine ⟨F, fun z => ?_⟩
  rcases z.property with hz | hz
  · change π (F ⟨z.val, Or.inl hz⟩) = z.val
    rw [hFa]
    exact a.frameLift_over hp s ⟨z.val, hz⟩
  · change π (F ⟨z.val, Or.inr hz⟩) = z.val
    rw [hFb]
    exact b.frameLift_over hp tb ⟨z.val, hz⟩

/-- Quaternion holonomy around a two-arc circle is trivial exactly when
the principal covering admits a continuous section over that circle. -/
theorem frameTransport_loop_eq_one_iff (a b : ChartArc M)
    (hab : a.right = b.left) (hba : b.right = a.left)
    (hi : Set.range a.path ∩ Set.range b.path = {a.left, a.right})
    (s : π ⁻¹' {a.left}) :
    frameTransport hp (a.loopPath b hab hba) s s = 1 ↔
      HasSection π (Set.range a.path ∪ Set.range b.path) := by
  constructor
  · exact a.hasSection_of_frameTransport_loop_eq_one hp b hab hba hi s
  · exact frameTransport_loop_eq_one_of_section hp (a.loopPath b hab hba)
      (a.loopPath_range b hab hba) (Or.inl ⟨_, rfl⟩) s

end ChartArc

end Wormholes.SmoothOne
