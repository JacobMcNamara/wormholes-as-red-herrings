module

public import Wormholes.PinCTimeParallel

/-!
# Vertical transport starts at the specified point and is horizontal

The proof uses the connection equation in the original local section
on the entire time interval. No stationarity of curvature is needed.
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

local notation "X" => c.basePath base hb
local notation "Z" => c.linePath base hb
local notation "horizontalLift" => c.horizontal base hb

local notation "z₀" => zeroTime c.width
local notation "m" => c.parallelTransportTo base hb
local notation "τ" => realTime c.width

theorem basePath_vertical (i : ChartIndex) (f : Times b → (collarCore).TotalSpace) (x : M)
    (h : ∀ t, (f t).proj = (t,x)) {s : ℝ} (hs : s ∈ Ioo (-b) b) :
    X i (f ∘ τ) =ᶠ[𝓝 s] fun t => (t,c.chart i x) := by
  filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
  simp only [basePath, Function.comp_apply, h, inChart, realTime, dite_eq_left hr]

theorem parallelTransportTo_vertical (i : ChartIndex) (p : (collarCore).TotalSpace)
    (hp : p.proj.2 ∈ cover i) (h₀ : p.proj.1 = z₀) {s : ℝ} (hs : s ∈ Ioo (-b) b) :
    horizontalLift i (m p ∘ τ) s := by
  let z := determinantCharacter V (((collarCore).localTriv i p).2)
  have hx := c.basePath_vertical base hb i (m p) p.proj.2 (c.parallelTransportTo_proj base hb p) hs
  have hz : Z i (m p ∘ τ) =ᶠ[𝓝 s] fun t =>
      timePhase (c.connectionForm i) (0,c.chart i p.proj.2) (t,c.chart i p.proj.2) * z := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
    change determinantCharacter V (((collarCore).localTriv i (m p (τ r))).2) = _
    rw [parallelTransportTo_line c base hb i p _ hp, inChart, h₀, realTime, dite_eq_left hr]
    rfl
  exact (horizontalAt_congr hx hz).mpr
    (temporal_zero_transport (c.chart i).open_target (c.smooth i) hs (c.chart_mem i hp) z)

theorem line_of_vertical (i : ChartIndex) (f : Times b → (collarCore).TotalSpace) (x : M) (hx : x ∈ cover i)
    (h : ∀ t, (f t).proj = (t,x))
    (hf : ∀ s ∈ Ioo (-b) b, horizontalLift i (f ∘ τ) s) (t : Times b) :
    determinantCharacter V (((collarCore).localTriv i (f t)).2) =
      timePhase (c.connectionForm i) (0,c.chart i x) (t.val,c.chart i x) *
        determinantCharacter V (((collarCore).localTriv i (f z₀)).2) := by
  have hz : ∀ s ∈ Ioo (-b) b, HorizontalAt (c.connectionForm i)
      (fun r => (r,c.chart i x)) (Z i (f ∘ τ)) s := by
    intro s hs
    exact (horizontalAt_congr (c.basePath_vertical base hb i f x h hs) EventuallyEq.rfl).mp (hf s hs)
  have he := temporal_zero_unique (c.chart i).open_target (c.smooth i) c.width
    (c.chart_mem i hx) _ hz t.property
  simp only [linePath, Function.comp_apply, realTime_val,
    show τ 0 = z₀ from realTime_val c.width (z₀)] at he
  exact he

end Wormholes.PinPlus.PinC.Tube
