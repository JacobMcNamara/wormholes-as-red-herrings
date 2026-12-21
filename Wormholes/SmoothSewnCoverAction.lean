module

public import Wormholes.SmoothSewnCoverBase

/-!
# The free quaternion action on a sewn covering space

The projection to the glued base descends because the paired lifts
lie over the two identified points. Its fibers are exactly the orbits
of the descended free action.
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne.Glue

open Topology PinPoint.Stable

variable {M N E : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace E] [MulAction FrameLifts E] {π : E → M}
    {B : Set M} {C : Set N} {a b : B}
    (gluing : Glue B C a b) (hp : IsQuotientCoveringMap π FrameLifts)
    (s : π ⁻¹' {a.val}) (t : π ⁻¹' {b.val})

instance sewnAction : MulAction FrameLifts (gluing.Sewn hp s t) where
  smul q := gluing.sewLift hp s t (fun x => gluing.sewMap hp s t (q • x)) (by
    intro r
    rw [← mul_smul, ← mul_smul]
    exact gluing.sewMap_smul_seam hp s t _)
  one_smul z := by
    obtain ⟨x, rfl⟩ := gluing.sewMap_surjective hp s t z
    exact congrArg (gluing.sewMap hp s t) (one_smul FrameLifts x)
  mul_smul q r z := by
    obtain ⟨x, rfl⟩ := gluing.sewMap_surjective hp s t z
    exact congrArg (gluing.sewMap hp s t) (mul_smul q r x)

@[simp] theorem sewMap_equiv (q : FrameLifts) (x : E) :
    gluing.sewMap hp s t (q • x) = q • gluing.sewMap hp s t x := rfl

instance sewnContinuousSMul : ContinuousConstSMul FrameLifts (gluing.Sewn hp s t) where
  continuous_const_smul q := (gluing.sewMap_quotient hp s t).continuous_iff.mpr
    ((gluing.sewMap_continuous hp s t).comp (hp.toContinuousConstSMul.continuous_const_smul q))

theorem sew_free (q : FrameLifts) (z : gluing.Sewn hp s t) (h : q • z = z) : q = 1 := by
  obtain ⟨x, rfl⟩ := gluing.sewMap_surjective hp s t z
  have he := gluing.sewMap_fiber_injective hp s t (hp.map_smul q (e := x)) h
  exact hp.isCancelSMul.right_cancel q 1 x (he.trans (one_smul _ _).symm)

def sewProj : gluing.Sewn hp s t → N :=
  gluing.sewLift hp s t (fun x => gluing.quotientMap (π x)) (by
    intro q
    rw [hp.map_smul, hp.map_smul, show π s.val = a.val from s.property,
      show π t.val = b.val from t.property, gluing.seam])

@[simp] theorem sewProj_map (x : E) : gluing.sewProj hp s t (gluing.sewMap hp s t x) = gluing.quotientMap (π x) := rfl

theorem sewProj_continuous : Continuous (gluing.sewProj hp s t) :=
  (gluing.sewMap_quotient hp s t).continuous_iff.mpr (gluing.cont.comp hp.continuous)

theorem sewProj_surjective : Function.Surjective (gluing.sewProj hp s t) := by
  intro y
  obtain ⟨x, rfl⟩ := gluing.onto y
  obtain ⟨z, rfl⟩ := hp.surjective x
  exact ⟨gluing.sewMap hp s t z, rfl⟩

theorem sewProj_quotient [CompactSpace M] [T2Space N] : IsQuotientMap (gluing.sewProj hp s t) :=
  IsQuotientMap.of_comp_isQuotientMap (gluing.sewMap_quotient hp s t)
    ((IsQuotientMap.of_surjective_continuous gluing.onto gluing.cont).comp hp.toIsQuotientMap)

@[simp] theorem sewProj_smul (q : FrameLifts) (z : gluing.Sewn hp s t) :
    gluing.sewProj hp s t (q • z) = gluing.sewProj hp s t z := by
  obtain ⟨x, rfl⟩ := gluing.sewMap_surjective hp s t z
  exact congrArg gluing.quotientMap (hp.map_smul q)

theorem sewProj_orbit (x y : gluing.Sewn hp s t) :
    gluing.sewProj hp s t x = gluing.sewProj hp s t y ↔ ∃ q : FrameLifts, q • y = x := by
  constructor
  · obtain ⟨u, rfl⟩ := gluing.sewMap_surjective hp s t x
    obtain ⟨v, rfl⟩ := gluing.sewMap_surjective hp s t y
    have partialTranspose (z w : E) (hz : π u = π z) (hw : π v = π w)
        (he : gluing.sewMap hp s t z = gluing.sewMap hp s t w) :
        ∃ q : FrameLifts, q • gluing.sewMap hp s t v = gluing.sewMap hp s t u := by
      obtain ⟨r, hr⟩ := hp.apply_eq_iff_mem_orbit.mp hz
      obtain ⟨r', hr'⟩ := hp.apply_eq_iff_mem_orbit.mp hw
      change r • z = u at hr
      change r' • w = v at hr'
      refine ⟨r * r'⁻¹, ?_⟩
      rw [← hr, ← hr', sewMap_equiv, sewMap_equiv, he, mul_smul, inv_smul_smul]
    intro h
    rcases (gluing.fiber _ _).mp h with h | ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact partialTranspose v v h rfl rfl
    · exact partialTranspose s.val t.val (hu.trans s.property.symm) (hv.trans t.property.symm)
        (gluing.sewMap_seam hp s t)
    · exact partialTranspose t.val s.val (hu.trans t.property.symm) (hv.trans s.property.symm)
        (gluing.sewMap_seam hp s t).symm
  · rintro ⟨q, rfl⟩
    exact gluing.sewProj_smul hp s t q y

end Wormholes.SmoothOne.Glue
