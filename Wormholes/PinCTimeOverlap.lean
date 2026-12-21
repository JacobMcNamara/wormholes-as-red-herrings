module

public import Wormholes.PinCTimeAtlas

/-!
# Removing the time dependence of Pinᶜ transitions

The circle path is specified by the connection. Its normalized lift
through the joint frame and line cover fixes the ambiguity in the
square root of the phase on each chart.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.Tube

open Filter
open scoped Topology

open Wormholes.Spatial.Germ.Cylinder
open Set
open scoped ContDiff

variable {V M VectorSpace ChartIndex : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Nontrivial V] [FiniteDimensional ℝ V] [TopologicalSpace M]
  [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  {b : ℝ} {cover : ChartIndex → Set M}

variable (c : Tube V VectorSpace cover b)

local notation "t₀" => zeroTime c.width

theorem line_deriv (i j : ChartIndex) {x : M} (hx : x ∈ cover i ∩ cover j) (t : ℝ) (ht : t ∈ Ioo (-b) b) :
    HasDerivAt (fun r => (determinantCharacter V (c.atlas.transition i j (realTime c.width r,x)) : ℂ))
      (↑(temporalPart (c.connectionForm i) (t,c.chart i x) - temporalPart (c.connectionForm j) (t,c.chart j x)) *
        Complex.I * (determinantCharacter V (c.atlas.transition i j (realTime c.width t,x)) : ℂ)) t := by
  let p (s : ℝ) := (realTime c.width s,x)
  have h₁ : ContinuousAt (realTime c.width) t :=
    tendsto_subtype_rng.mpr (realTime_deriv c.width ht).continuousAt
  have h₂ (i : ChartIndex) : HasDerivAt (inChart (c.chart i) ∘ p) (1,0) t :=
    (realTime_deriv c.width ht).prodMk (hasDerivAt_const t (c.chart i x))
  have hv (i : ChartIndex) : inChart (c.chart i) (p t) = (t,c.chart i x) := by
    simp only [inChart, p, realTime, dite_eq_left ht]
  have h := c.overlap i j p t _ _ hx (h₁.prodMk_nhds continuousAt_const) (h₂ i) (h₂ j)
  rw [hv, hv] at h
  exact h

theorem line_overlap (i j : ChartIndex) {x : M} (hx : x ∈ cover i ∩ cover j) (t : Times b) :
    Circle.exp (c.angle j (t,x)) * determinantCharacter V (c.atlas.transition i j (t,x)) *
      (Circle.exp (c.angle i (t,x)))⁻¹ = determinantCharacter V (c.atlas.transition i j (t₀,x)) := by
  have h := phase_overlap
    (a := fun s => temporalPrimitive (c.connectionForm j) (s,c.chart j x))
    (c := fun s => temporalPrimitive (c.connectionForm i) (s,c.chart i x))
    (a' := fun s => temporalPart (c.connectionForm j) (s,c.chart j x))
    (c' := fun s => temporalPart (c.connectionForm i) (s,c.chart i x))
    (g := fun s => determinantCharacter V (c.atlas.transition i j (realTime c.width s,x))) c.width
    (fun _ hs => temporalPrimitive_time (c.chart j).open_target (c.smooth j) hs (c.chart_mem j hx.2))
    (fun _ hs => temporalPrimitive_time (c.chart i).open_target (c.smooth i) hs (c.chart_mem i hx.1))
    (c.line_deriv i j hx) (temporalPrimitive_zero _ _) (temporalPrimitive_zero _ _) t.property
  rw [realTime_val, show realTime c.width 0 = t₀ from realTime_val c.width (t₀)] at h
  exact h

def multiplier (i : ChartIndex) (p : Times b × M) := phaseLift V (c.angle i p)

theorem multiplier_start (i : ChartIndex) (x : M) : c.multiplier i (t₀,x) = 1 := by
  rw [multiplier, angle_start, phaseLift_zero]

theorem multiplier_continuous (i : ChartIndex) : ContinuousOn (c.multiplier i) (tubeSets cover b i) :=
  continuous_phaseLift.comp_continuousOn (c.angle_continuous i)

theorem angle_path (i : ChartIndex) {x : M} (hx : x ∈ cover i) :
    Continuous (fun t : Times b => c.angle i (t,x)) :=
  (c.angle_continuous i).comp_continuous (continuous_id.prodMk continuous_const)
    (fun _ => hx)

theorem multiplier_unique (i : ChartIndex) {x : M} (hx : x ∈ cover i) (f : Times b → pinC V)
    (hf : Continuous f) (h₀ : f (t₀) = 1)
    (hp : ∀ t, project V (f t) = (1,Circle.exp (c.angle i (t,x)))) :
    f = fun t => c.multiplier i (t,x) := by
  have : PreconnectedSpace (Times b) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  exact phaseLift_comp_unique (t₀) _ (c.angle_path i hx) (c.angle_start i x) f hf h₀ hp

theorem multiplier_overlap (i j : ChartIndex) (p : Times b × M) (hx : p.2 ∈ cover i ∩ cover j) :
    c.atlas.transition i j (t₀,p.2) * c.multiplier i p =
      c.multiplier j p * c.atlas.transition i j p := by
  have : PreconnectedSpace (Times b) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have hk : Continuous (fun t : Times b => c.atlas.transition i j (t,p.2)) :=
    (c.cont i j).comp_continuous (continuous_id.prodMk continuous_const) (fun _ => hx)
  exact phaseLift_overlap (t₀) _ _ _ hk (c.angle_path i hx.1) (c.angle_path j hx.2)
    (c.angle_start i _) (c.angle_start j _) (c.frame_fixed i j _ hx)
    (c.line_overlap i j hx) p.1

end Wormholes.PinPlus.PinC.Tube
