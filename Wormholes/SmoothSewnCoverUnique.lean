module

public import Wormholes.SmoothSewnCoverAction

/-!
# Uniqueness of the covering obtained by sewing

Any continuous equivariant map into a principal covering above the
identified base which agrees on the chosen lifts factors through
the same sewn space. The factor is uniquely determined on all points.
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne.Glue

open Topology PinPoint.Stable

variable {M N E H : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace E] [TopologicalSpace H] [MulAction FrameLifts E] [MulAction FrameLifts H]
    {π : E → M} {ρ : H → N} {B : Set M} {C : Set N} {a b : B}
    (gluing : Glue B C a b) (hp : IsQuotientCoveringMap π FrameLifts)
    (s : π ⁻¹' {a.val}) (t : π ⁻¹' {b.val})

theorem sew_unique [CompactSpace E] [T2Space H] (hq : IsQuotientCoveringMap ρ FrameLifts)
    (g : E → H) (hg : Continuous g) (he : ∀ (q : FrameLifts) z, g (q • z) = q • g z)
    (hπ : ∀ z, ρ (g z) = gluing.quotientMap (π z)) (hglue : g s.val = g t.val) :
    ∃! e : gluing.Sewn hp s t ≃ₜ H, (∀ z, e (gluing.sewMap hp s t z) = g z) ∧
      (∀ z, ρ (e z) = gluing.sewProj hp s t z) ∧
      (∀ (q : FrameLifts) z, e (q • z) = q • e z) := by
  have h : ∀ q : FrameLifts, g (q • s.val) = g (q • t.val) := by
    intro q
    rw [he, he, hglue]
  let d := gluing.sewLift hp s t g h
  have hd (z : gluing.Sewn hp s t) : ρ (d z) = gluing.sewProj hp s t z := by
    obtain ⟨x, rfl⟩ := gluing.sewMap_surjective hp s t z
    exact hπ x
  have hdq (q : FrameLifts) (z : gluing.Sewn hp s t) : d (q • z) = q • d z := by
    obtain ⟨x, rfl⟩ := gluing.sewMap_surjective hp s t z
    exact he q x
  have hi : Function.Injective d := by
    intro x y hxy
    obtain ⟨q, rfl⟩ := (gluing.sewProj_orbit hp s t x y).mp (by rw [← hd, ← hd, hxy])
    have hq' : q = 1 := hq.isCancelSMul.right_cancel _ _ (d y)
      (by rw [← hdq, hxy, one_smul])
    rw [hq', one_smul]
  have hs : Function.Surjective d := by
    intro y
    obtain ⟨z, hz⟩ := gluing.sewProj_surjective hp s t (ρ y)
    obtain ⟨q, hq'⟩ := hq.apply_eq_iff_mem_orbit.mp (hz.symm.trans (hd z).symm)
    exact ⟨q • z, (hdq q z).trans hq'⟩
  let e := Equiv.ofBijective d ⟨hi, hs⟩
  have ce : Continuous e := gluing.sewLift_continuous hp s t g h hg
  refine ⟨ce.homeoOfEquivCompactToT2, ⟨fun _ => rfl, hd, hdq⟩, ?_⟩
  intro j hj
  ext z
  obtain ⟨x, rfl⟩ := gluing.sewMap_surjective hp s t z
  exact hj.1 x

end Wormholes.SmoothOne.Glue
