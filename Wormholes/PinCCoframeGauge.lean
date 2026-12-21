module

public import Wormholes.PinCCoframeLift
public import Wormholes.PinPlusChangeGauge
public import Wormholes.PinCTimeConnection

/-!
# Reduction to time-independent frame transitions

The change of coframe is lifted through the Pin⁺ subgroup.
Consequently it acts trivially on the complex determinant line. Its change
of the coupled cocycle is the identity at time zero.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.TimeDependentCoframes

open Filter
open scoped Topology

open Wormholes.Spatial.Germ.Cylinder
open Set
open scoped ContDiff

variable {V M VectorSpace ChartIndex : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Nontrivial V] [FiniteDimensional ℝ V] [TopologicalSpace M]
  [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  {b : ℝ} {cover : ChartIndex → Set M}

variable (coframes : TimeDependentCoframes V VectorSpace cover b)

local notation "z₀" => zeroTime coframes.width


abbrev fixedAtlas := coframes.atlas.changeGauge coframes.gauge

theorem fixed_continuous (i j : ChartIndex) :
    ContinuousOn (coframes.fixedAtlas.transition i j) (tubeSets cover b i ∩ tubeSets cover b j) :=
  coframes.atlas.continuous_changeGauge coframes.gauge coframes.cont coframes.continuous_gauge i j

theorem fixed_start (i j : ChartIndex) (x : M) (hx : x ∈ cover i ∩ cover j) :
    coframes.fixedAtlas.transition i j (z₀,x) = coframes.atlas.transition i j (z₀,x) := by
  rw [fixedAtlas, coframes.atlas.changeGauge_transition coframes.gauge i j (z₀,x) hx,
    coframes.gauge_start j x hx.2,
    coframes.gauge_start i x hx.1, one_mul, inv_one, mul_one]

theorem fixed_frame (i j : ChartIndex) (p : Times b × M) (hx : p.2 ∈ cover i ∩ cover j) :
    frame V (coframes.fixedAtlas.transition i j p) = frame V (coframes.atlas.transition i j (z₀,p.2)) := by
  rw [fixedAtlas, coframes.atlas.changeGauge_transition coframes.gauge i j p hx, map_mul, map_mul, map_inv,
    coframes.gauge_frame_change i j p hx, mul_inv_cancel_right]

theorem fixed_line (i j : ChartIndex) (p : Times b × M) :
    determinantCharacter V (coframes.fixedAtlas.transition i j p) = determinantCharacter V
      (coframes.atlas.transition i j p) := by
  by_cases hx : p.2 ∈ cover i ∩ cover j
  · rw [fixedAtlas, coframes.atlas.changeGauge_transition coframes.gauge i j p hx, map_mul, map_mul, map_inv,
      gauge_line, gauge_line, one_mul, inv_one, mul_one]
  · rw [coframes.fixedAtlas.transition_of_notMem i j p hx, coframes.atlas.transition_of_notMem i j p hx]

def fixed : Tube V VectorSpace cover b where
  width := coframes.width
  chart := coframes.chart
  source := coframes.source
  atlas := coframes.fixedAtlas
  cont := coframes.fixed_continuous
  frame_fixed i j x hx t := by
    rw [coframes.fixed_frame i j (t,x) hx, coframes.fixed_start i j x hx]
  connectionForm := coframes.connectionForm
  smooth := coframes.smooth
  overlap i j p s u v hx hc hi hj := by
    simp only [fixed_line]
    exact coframes.overlap i j p s u v hx hc hi hj

theorem fixed_slice (i j : ChartIndex) (x : M) (hx : x ∈ cover i ∩ cover j) :
    coframes.fixed.slice.transition i j x = coframes.atlas.transition i j (z₀,x) :=
  coframes.fixed_start i j x hx

theorem fixed_slice_eq : coframes.fixed.slice = coframes.atlas.atTime (z₀) := by
  apply Cocycle.ext
  funext i j x hx
  rw [← Cocycle.transition_eq, ← Cocycle.transition_eq]
  exact coframes.fixed_slice i j x hx

def Symmetric : Prop :=
  ∀ i, InfinitesimalGaugeSymmetry (coframes.connectionForm i) (coframes.chart i).target b

theorem fixed_symmetric : coframes.fixed.Symmetric ↔ coframes.Symmetric := Iff.rfl

theorem fixed_isometry (i : ChartIndex) (p : Times b × M) (hx : p.2 ∈ cover i) (u v : ℝ × VectorSpace) :
    inner ℝ (coframes.coframeAt i (z₀,p.2) u) (coframes.coframeAt i (z₀,p.2) v) =
      (coframes.metric i).spacetimeMetric p.1.val p.2 u v := by
  rw [(coframes.metric i).at_zero hx p.1.property]
  exact coframes.isometry i (z₀,p.2) hx u v

end Wormholes.PinPlus.PinC.TimeDependentCoframes
