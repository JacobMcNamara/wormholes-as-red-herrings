module

public import Wormholes.SmoothFamilySlice
public import Mathlib.Topology.Covering.Quotient

/-! # Principal coverings restricted to a family parameter

The induced action is a named definition, installed only locally by the
results below. No global instance on parameter fibers is introduced.
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology

variable {G E T M : Type*} [Group G]
  [TopologicalSpace E] [TopologicalSpace T] [TopologicalSpace M]
  [MulAction G E] {p : E → T × M}

/-- The fixed-parameter subspace of a product is canonically its second factor. -/
def sliceBase (t : T) : {x : T × M // x.1 = t} ≃ₜ M where
  toFun x := x.val.2
  invFun y := ⟨(t, y), rfl⟩
  left_inv := by
    rintro ⟨⟨r, y⟩, hr⟩
    change r = t at hr
    subst r
    rfl
  right_inv _ := rfl
  continuous_toFun := continuous_snd.comp continuous_subtype_val
  continuous_invFun := (continuous_const.prodMk continuous_id).subtype_mk _

/-- Deck transformations preserve the parameter and therefore act on each slice. -/
@[instance_reducible] def sliceAction (hp : IsQuotientCoveringMap p G) (t : T) :
    MulAction G {z : E // (p z).1 = t} where
  smul q z := ⟨q • z.val, by rw [hp.map_smul]; exact z.property⟩
  one_smul z := Subtype.ext (one_smul G z.val)
  mul_smul q r z := Subtype.ext (mul_smul q r z.val)

@[simp] theorem sliceAction_smul_val (hp : IsQuotientCoveringMap p G) (t : T)
    (q : G) (z : {z : E // (p z).1 = t}) :
    letI := sliceAction hp t
    (q • z).val = q • z.val := rfl

/-- Restriction of a covering to a product slice remains a covering. -/
theorem slice_isCoveringMap (hp : IsCoveringMap p) (t : T) :
    IsCoveringMap (slice p t) :=
  (hp.restrictPreimage {x : T × M | x.1 = t}).homeomorph_comp (sliceBase t)

omit [TopologicalSpace E] [TopologicalSpace T] [TopologicalSpace M] in
theorem slice_surjective (hp : Function.Surjective p) (t : T) :
    Function.Surjective (slice p t) := by
  intro y
  obtain ⟨z, hz⟩ := hp (t, y)
  exact ⟨⟨z, congrArg Prod.fst hz⟩, congrArg Prod.snd hz⟩

/-- A principal covering restricts to a principal covering on each slice,
using the explicitly specified local action `sliceAction hp t`. -/
theorem slice_cover (hp : IsQuotientCoveringMap p G) (t : T) :
    letI := sliceAction hp t
    IsQuotientCoveringMap (slice p t) G := by
  let := sliceAction hp t
  have hcont : ContinuousConstSMul G {z : E // (p z).1 = t} :=
    { continuous_const_smul := fun q =>
      ((hp.continuous_const_smul q).comp continuous_subtype_val).subtype_mk _ }
  have hcancel : IsCancelSMul G {z : E // (p z).1 = t} :=
    { right_cancel' := fun q r z he =>
      hp.isCancelSMul.right_cancel q r z.val (congrArg Subtype.val he) }
  apply (isQuotientCoveringMap_iff_isCoveringMap_and (slice p t) G).mpr
  refine ⟨slice_isCoveringMap hp.isCoveringMap t,
    slice_surjective hp.toIsQuotientMap.surjective t, hcont, hcancel, ?_⟩
  intro x y
  rw [MulAction.mem_orbit_iff]
  constructor
  · intro he
    have hpEq : p x.val = p y.val :=
      Prod.ext (x.property.trans y.property.symm) he
    obtain ⟨q, hq⟩ := (hp.apply_eq_iff_mem_orbit.mp hpEq)
    exact ⟨q, Subtype.ext hq⟩
  · rintro ⟨q, rfl⟩
    exact congrArg Prod.snd (hp.map_smul q)

end Wormholes.SmoothOne
