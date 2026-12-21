module

public import Wormholes.SmoothGaugeOn
public import Wormholes.SmoothFrameLoopBase

/-! # Gauges determined by continuous sections over a compact subset -/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology PinPoint.Stable

variable {E H M : Type*} [TopologicalSpace E] [TopologicalSpace H] [TopologicalSpace M]
  [MulAction FrameLifts E] [MulAction FrameLifts H] {π : E → M} {ρ : H → M}

/-- A cover of a Hausdorff space is Hausdorff. -/
theorem frameCover_t2 [T2Space M] (hp : IsQuotientCoveringMap π FrameLifts) : T2Space E := by
  constructor
  intro x y hne
  by_cases he : π x = π y
  · exact hp.isCoveringMap.isSeparatedMap x y he hne
  · obtain ⟨U,V,hU,hV,hx,hy,hd⟩ := t2_separation he
    exact ⟨π ⁻¹' U,π ⁻¹' V,hU.preimage hp.continuous,hV.preimage hp.continuous,
      hx,hy,hd.preimage π⟩

namespace GaugeOn

/-- Matching sections of two principal covers determines an equivariant gauge.
Compactness supplies continuity of the inverse sheet coordinates. -/
theorem of_sections [T2Space M] (hp : IsQuotientCoveringMap π FrameLifts)
    (hq : IsQuotientCoveringMap ρ FrameLifts) {frameAxes₁ : FrameAxes E} {frameAxes₂ : FrameAxes H}
    {S : Set M} [CompactSpace S] (f : C(S,E)) (g : C(S,H))
    (hf : ∀ x, π (f x) = x.val) (hg : ∀ x, ρ (g x) = x.val)
    (ha : ∀ x, frameAxes₂.axis (g x) = frameAxes₁.axis (f x)) :
    ∃ gaugeMap : GaugeOn π ρ frameAxes₁ frameAxes₂ S, ∀ (r : FrameLifts) (x : S) (hx : π (r • f x) ∈ S),
      gaugeMap.map ⟨r • f x,hx⟩ = r • g x := by
  let : T2Space E := frameCover_t2 hp
  let q : (Σ _ : FrameLifts, S) → π ⁻¹' S :=
    fun z => ⟨z.1 • f z.2,by
      change π (z.1 • f z.2) ∈ S
      rw [hp.map_smul,hf]
      exact z.2.property⟩
  have hqcont : Continuous q := continuous_sigma fun r =>
    ((hp.continuous_const_smul r).comp f.continuous).subtype_mk _
  have hqi : Function.Injective q := by
    rintro ⟨r,x⟩ ⟨t,y⟩ he
    have hb := congrArg (fun z : π ⁻¹' S => π z.val) he
    change π (r • f x) = π (t • f y) at hb
    rw [hp.map_smul,hp.map_smul,hf,hf] at hb
    obtain rfl := Subtype.ext hb
    have hr : r = t := hp.isCancelSMul.right_cancel _ _ (f x) (congrArg Subtype.val he)
    subst t
    rfl
  have hqs : Function.Surjective q := by
    intro z
    let x : S := ⟨π z.val,z.property⟩
    obtain ⟨r,hr⟩ := hp.apply_eq_iff_mem_orbit.mp (hf x).symm
    exact ⟨⟨r,x⟩,Subtype.ext hr⟩
  let e := Equiv.ofBijective q ⟨hqi,hqs⟩
  let target : (Σ _ : FrameLifts, S) → H := fun z => z.1 • g z.2
  have htcont : Continuous target := continuous_sigma fun r =>
    (hq.continuous_const_smul r).comp g.continuous
  let η : π ⁻¹' S → H := target ∘ e.symm
  have hη (z : Σ _ : FrameLifts, S) : η (q z) = target z := by
    change target (e.symm (e z)) = target z
    rw [Equiv.symm_apply_apply]
  have hηcont : Continuous η := by
    apply (hqcont.isClosedMap.isQuotientMap hqcont hqs).continuous_iff.mpr
    have he : η ∘ q = target := funext hη
    rw [he]
    exact htcont
  let gaugeMap : GaugeOn π ρ frameAxes₁ frameAxes₂ S :=
    { map := ⟨η,hηcont⟩
      base := by
        intro z
        obtain ⟨⟨r,x⟩,rfl⟩ := hqs z
        change ρ (η (q ⟨r,x⟩)) = π (r • f x)
        rw [hη]
        change ρ (r • g x) = π (r • f x)
        rw [hq.map_smul,hp.map_smul,hg,hf]
      axes := by
        intro z
        obtain ⟨⟨r,x⟩,rfl⟩ := hqs z
        change frameAxes₂.axis (η (q ⟨r,x⟩)) = frameAxes₁.axis (r • f x)
        rw [hη]
        change frameAxes₂.axis (r • g x) = frameAxes₁.axis (r • f x)
        rw [frameAxes₂.equiv,frameAxes₁.equiv,ha]
      equiv := by
        intro r z hz
        obtain ⟨⟨t,x⟩,rfl⟩ := hqs z
        have he : (⟨r • (q ⟨t,x⟩).val,hz⟩ : π ⁻¹' S) = q ⟨r*t,x⟩ :=
          Subtype.ext (mul_smul r t (f x)).symm
        change η ⟨r • (q ⟨t,x⟩).val,hz⟩ = r • η (q ⟨t,x⟩)
        rw [he,hη,hη]
        exact mul_smul r t (g x) }
  refine ⟨gaugeMap,?_⟩
  intro r x hx
  exact hη ⟨r,x⟩

end GaugeOn

end Wormholes.SmoothOne
