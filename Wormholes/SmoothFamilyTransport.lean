module

public import Wormholes.SmoothFamilyCover
public import Wormholes.SmoothFrameTravel

/-!
# Locally constant transport in a family of frame covers with boundary lifts

The lifted endpoint varies continuously by homotopy lifting. For each
quaternion, agreement with the corresponding translate of the target
lift is an open condition by local injectivity of the covering.
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology PinPoint.Stable

variable {T M E : Type*} [TopologicalSpace T] [TopologicalSpace M]
    [TopologicalSpace E] [MulAction FrameLifts E] {p : E → T × M}
    (hp : IsQuotientCoveringMap p FrameLifts)

/-- Along a fixed path the relative frame transport is locally constant for
an arbitrary parameter space and independently varying continuous lifts. -/
theorem locallyConstant_frameTransport {x y : M} (γ : Path x y)
    (a : ∀ t : T, slice p t ⁻¹' {x}) (b : ∀ t : T, slice p t ⁻¹' {y})
    (ha : Continuous (fun t => (a t).val.val)) (hb : Continuous (fun t => (b t).val.val)) :
    IsLocallyConstant (fun t =>
      letI := sliceAction hp t
      frameTransport (slice_cover hp t) γ (a t) (b t)) := by
  let H : C(unitInterval × T, T × M) :=
    ⟨fun z => (z.2, γ z.1), continuous_snd.prodMk (γ.continuous.comp continuous_fst)⟩
  let i : C(T, E) := ⟨fun t => (a t).val.val, ha⟩
  have h₀ (t : T) : H (0, t) = p (i t) :=
    Prod.ext (a t).val.property.symm (γ.source.trans (a t).property.symm)
  let L := hp.isCoveringMap.liftHomotopy H i h₀
  have hL (t : T) (u : unitInterval) : p (L (u, t)) = (t, γ u) :=
    congrFun (hp.isCoveringMap.liftHomotopy_lifts H i h₀) (u, t)
  let r : C(T, E) := ⟨fun t => L (1, t), L.continuous.comp (continuous_const.prodMk continuous_id)⟩
  apply IsLocallyConstant.iff_isOpen_fiber.mpr
  intro q
  let j : C(T, E) := ⟨fun t => q⁻¹ • (b t).val.val, (hp.continuous_const_smul q⁻¹).comp hb⟩
  have he : p ∘ r = p ∘ j := by
    funext t
    change p (L (1, t)) = p (q⁻¹ • (b t).val.val)
    rw [hp.map_smul, hL]
    exact Prod.ext (b t).val.property.symm (γ.target.trans (b t).property.symm)
  have htest : (fun t =>
      letI := sliceAction hp t
      frameTransport (slice_cover hp t) γ (a t) (b t)) ⁻¹' {q} = {t | r t = j t} := by
    ext t
    let := sliceAction hp t
    let Γ : C(unitInterval, {z : E // (p z).1 = t}) :=
      ⟨fun u => ⟨L (u, t), congrArg Prod.fst (hL t u)⟩,
        (L.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
    have hl : slice p t ∘ Γ = γ := funext fun u => congrArg Prod.snd (hL t u)
    have hz : Γ 0 = (a t).val :=
      Subtype.ext (hp.isCoveringMap.liftHomotopy_zero H i h₀ t)
    have hend := (slice_cover hp t).isCoveringMap.monodromy_eq_apply_one hl hz
    change frameTransport (slice_cover hp t) γ (a t) (b t) = q ↔ r t = j t
    rw [frameTransport_eq_iff]
    constructor
    · intro h
      exact congrArg Subtype.val (hend.symm.trans (congrArg Subtype.val h))
    · intro h
      exact Subtype.ext (hend.trans (Subtype.ext h))
  rw [htest]
  exact hp.isCoveringMap.isLocalHomeomorph.isLocallyInjective.isOpen_eqLocus
    r.continuous j.continuous he

/-- Finitely many marked ends allow a single neighborhood on which the
entire boundary transport function is constant. -/
theorem locallyConstant_qAt {B : Set M} (h : Classified B)
    (l : ∀ (t : T) (x : B), slice p t ⁻¹' {x.val})
    (hl : ∀ x, Continuous (fun t => (l t x).val.val)) [Finite B] :
    IsLocallyConstant (fun t =>
      letI := sliceAction hp t
      h.qAt (slice_cover hp t) (l t)) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro t
  refine Filter.Eventually.mono (Filter.eventually_all.mpr ?_) (fun _ he => funext he)
  intro x
  exact (locallyConstant_frameTransport hp (h.travel x)
    (fun u => l u x) (fun u => l u (h.mate x)) (hl x) (hl (h.mate x))).eventually_eq t

end Wormholes.SmoothOne
