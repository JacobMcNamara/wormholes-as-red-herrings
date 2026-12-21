module

public import Wormholes.PinCTimeTranslations
public import Wormholes.PinCTimeIsometry

/-!
# Preservation of the gauge field and metric under local translations

Every assertion about a translation uses its actual domain. The
infinitesimal vertical motion is the horizontal lift for d + i A.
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

variable (base : M → ChartIndex) (hb : ∀ x, x ∈ cover (base x))

local notation "collarCore" => c.core base hb

local notation "basePath" => c.basePath base hb
local notation "horizontalLift" => c.horizontal base hb

local notation "σ" => c.shift base hb

theorem shift_horizontal (h : c.Symmetric) (i : ChartIndex) (p : ℝ → (collarCore).TotalSpace) (a : ℝ)
    {s : ℝ} (hp : (p s).proj.2 ∈ cover i) (hc : ContinuousAt (fun r => (p r).proj.2) s)
    (hdp : DifferentiableAt ℝ (basePath i p) s) (hs : p s ∈ (σ a).source) :
    horizontalLift i (fun r => σ a (p r)) s ↔ horizontalLift i p s := by
  have hu : ∀ᶠ r in 𝓝 s, (p r).proj.2 ∈ cover i := hc ((c.isOpen i).mem_nhds hp)
  have hd : DifferentiableAt ℝ (fun r => (p r).proj.1.val + a) s :=
    hdp.fst.add_const a
  have ht := (realTime_deriv c.width ((c.shift_source base hb a _).mp hs)).differentiableAt.comp s hd
  exact c.parallelTransportTo_horizontal base hb h i p (fun r => realTime c.width ((p r).proj.1.val + a))
    hdp hu ht

theorem shift_metric (i : ChartIndex) (m : StaticMetric (cover i) b VectorSpace) (a : ℝ) (p :
    (collarCore).TotalSpace)
    (hp : p.proj.2 ∈ cover i) (hs : p ∈ (σ a).source) (u v : ℝ × VectorSpace) :
    m.spacetimeMetric (p.proj.1.val + a) (σ a p).proj.2 u v = m.spacetimeMetric p.proj.1.val p.proj.2 u v :=
  (m.at_zero hp ((c.shift_source base hb a p).mp hs) u v).trans
    (m.at_zero hp p.proj.1.property u v).symm

theorem shift_frame (i : ChartIndex) (a : ℝ) (p : (collarCore).TotalSpace) (hp : p.proj.2 ∈ cover i) :
    frame V (((collarCore).localTriv i (σ a p)).2) = frame V (((collarCore).localTriv i p).2) :=
  c.parallelTransportTo_frame base hb i p _ hp

theorem shift_vertical_velocity (i : ChartIndex) (p : (collarCore).TotalSpace) (hp : p.proj.2 ∈ cover i)
    {a : ℝ} (ha : p ∈ (σ a).source) :
    HasDerivAt (fun s => (determinantCharacter V (((collarCore).localTriv i (σ s p)).2) : ℂ))
      (-(c.connectionForm i (p.proj.1.val + a,c.chart i p.proj.2) (1,0) : ℂ) *
        Complex.I * (determinantCharacter V (((collarCore).localTriv i (σ a p)).2) : ℂ)) a := by
  let t := p.proj.1.val
  let x := c.chart i p.proj.2
  let z := determinantCharacter V (((collarCore).localTriv i p).2)
  let B := temporalPrimitive (c.connectionForm i)
  have h₀ : t + a ∈ Ioo (-b) b := ha
  have h₁ := temporalPrimitive_time (c.chart i).open_target (c.smooth i) h₀ (c.chart_mem i hp)
  have hd : HasDerivAt (fun s => B (t,x) - B (t+s,x))
      (-(c.connectionForm i (t+a,x) (1,0))) a := by
    have hh := (hasDerivAt_const a (B (t,x))).sub (h₁.comp a ((hasDerivAt_id' a).const_add t))
    rw [mul_one, zero_sub] at hh
    exact hh
  have he : (fun s => (determinantCharacter V (((collarCore).localTriv i (σ s p)).2) : ℂ)) =ᶠ[𝓝 a]
      fun s => (Circle.exp (B (t,x) - B (t+s,x)) : ℂ) * (z : ℂ) := by
    have hu : ∀ᶠ s in 𝓝 a, t + s ∈ Ioo (-b) b :=
      (continuousAt_const.add continuousAt_id) (isOpen_Ioo.mem_nhds h₀)
    filter_upwards [hu] with s hs
    rw [shift_apply, parallelTransportTo_line c base hb i p _ hp, Circle.coe_mul]
    show (Circle.exp (B (t,x) - B ((realTime c.width (t+s)).val,x)) : ℂ) * (z : ℂ) = _
    rw [realTime, dite_eq_left hs]
  have hh := ((phase_deriv hd).mul_const (z : ℂ)).congr_of_eventuallyEq he
  rw [Complex.ofReal_neg, mul_assoc _ _ (z : ℂ), ← he.eq_of_nhds] at hh
  exact hh

end Wormholes.PinPlus.PinC.Tube
