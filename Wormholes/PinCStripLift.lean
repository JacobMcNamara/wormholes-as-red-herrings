module

public import Wormholes.PinCTimeAtlas
public import Mathlib.Topology.Homotopy.Lifting

/-!
# Covering lifts normalized on the central slice

Contract each time interval to zero while keeping the spatial coordinate
fixed. Homotopy lifting gives a continuous family of lifts on the whole
chart. Uniqueness only needs connectedness of each time interval, so
the chart domain can have any number of components.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC

variable {CoveringSpace H M : Type*} [TopologicalSpace CoveringSpace] [TopologicalSpace H] [TopologicalSpace M]
  {b : ℝ} {U : Set M}

private def scaleTime (hb : 0 < b) (s : unitInterval) (t : Times b) : Times b :=
  ⟨s.val * t.val, (convex_Ioo (-b) b).smul_mem_of_zero_mem
    (zeroTime hb).property t.property s.property⟩

private theorem scaleTime_zero (hb : 0 < b) (t : Times b) :
    scaleTime hb 0 t = zeroTime hb := Subtype.ext (zero_mul _)

private theorem scaleTime_one (hb : 0 < b) (t : Times b) :
    scaleTime hb 1 t = t := Subtype.ext (one_mul _)

private theorem scaleTime_center (hb : 0 < b) (s : unitInterval) :
    scaleTime hb s (zeroTime hb) = zeroTime hb := Subtype.ext (mul_zero _)

/-- Extend a constant choice of lift at time zero to the strip. -/
theorem strip_lift (hb : 0 < b) {π : CoveringSpace → H} (hπ : IsCoveringMap π) (g : CoveringSpace)
    (f : Times b × M → H) (hf : ContinuousOn f (Prod.snd ⁻¹' U))
    (h0 : ∀ x ∈ U, f (zeroTime hb,x) = π g) :
    ∃ l : Times b × M → CoveringSpace, ContinuousOn l (Prod.snd ⁻¹' U) ∧
      (∀ x ∈ U, l (zeroTime hb,x) = g) ∧ (∀ p, p.2 ∈ U → π (l p) = f p) := by
  classical
  let S := (Prod.snd : Times b × M → M) ⁻¹' U
  let F : C(unitInterval × S, H) :=
    ⟨fun z => f (scaleTime hb z.1 z.2.val.1, z.2.val.2), by
      refine hf.comp_continuous ?_ (fun z => z.2.property)
      exact (((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd).fst)).subtype_mk
          _).prodMk (continuous_subtype_val.comp continuous_snd).snd⟩
  let c : C(S,CoveringSpace) := ContinuousMap.const S g
  have hF (q : S) : F (0,q) = π (c q) := by
    change f (scaleTime hb 0 q.val.1,q.val.2) = π g
    rw [scaleTime_zero, h0 _ q.property]
  let L := hπ.liftHomotopy F c hF
  have hp (s : unitInterval) (q : S) :
      π (L (s,q)) = f (scaleTime hb s q.val.1,q.val.2) :=
    congrFun (hπ.liftHomotopy_lifts F c hF) (s,q)
  let l (p : Times b × M) := if h : p ∈ S then L (1,⟨p,h⟩) else g
  have hl (p : Times b × M) (h : p ∈ S) : l p = L (1,⟨p,h⟩) := dite_eq_left h
  refine ⟨l, ?_, ?_, ?_⟩
  · apply continuousOn_iff_continuous_domRestrict.mpr
    exact (L.continuous.comp (continuous_const.prodMk continuous_id)).congr
      (fun q => (hl q.val q.property).symm)
  · intro x hx
    let q : S := ⟨(zeroTime hb,x),hx⟩
    have he : (fun s => L (s,q)) = (fun _ : unitInterval => g) := by
      apply hπ.eq_of_comp_eq (L.continuous.comp (continuous_id.prodMk continuous_const))
        continuous_const _ 0 (hπ.liftHomotopy_zero F c hF q)
      funext s
      change π (L (s,q)) = π g
      rw [hp]
      change f (scaleTime hb s (zeroTime hb),x) = π g
      rw [scaleTime_center, h0 _ hx]
    exact (hl _ hx).trans (congrFun he 1)
  · intro p hpU
    rw [hl p hpU, hp, scaleTime_one]

/-- Two continuous covering lifts with the same restriction to time zero
agree everywhere on the strip over the chart domain. -/
theorem strip_lift_unique (hb : 0 < b) {π : CoveringSpace → H} (hπ : IsCoveringMap π)
    {u v : Times b × M → CoveringSpace} (hu : ContinuousOn u (Prod.snd ⁻¹' U))
    (hv : ContinuousOn v (Prod.snd ⁻¹' U))
    (h0 : ∀ x ∈ U, u (zeroTime hb,x) = v (zeroTime hb,x))
    (hp : ∀ p, p.2 ∈ U → π (u p) = π (v p)) :
    ∀ p, p.2 ∈ U → u p = v p := by
  have : PreconnectedSpace (Times b) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  rintro ⟨t,x⟩ hx
  let path (s : Times b) := (s,x)
  have hc : Continuous path := continuous_id.prodMk continuous_const
  have he : u ∘ path = v ∘ path :=
    hπ.eq_of_comp_eq (hu.comp_continuous hc (fun _ => hx))
      (hv.comp_continuous hc (fun _ => hx)) (funext fun s => hp (s,x) hx)
        (zeroTime hb) (h0 x hx)
  exact congrFun he t

end Wormholes.PinPlus.PinC
