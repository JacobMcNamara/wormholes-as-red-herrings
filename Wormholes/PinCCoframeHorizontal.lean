module

public import Wormholes.PinCCoframeEquiv
public import Wormholes.PinCTimeHorizontal

/-!
# The horizontal equation before and after changing coframes

The determinant coordinate is unchanged wherever the projected point
belongs to the chart. This suffices for the derivative at a parameter
where the spatial projection of the curve is continuous.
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


variable (base : M → ChartIndex) (hb : ∀ x, x ∈ cover (base x))

local notation "collarCore" => coframes.core base hb
local notation "fixedCore" => coframes.fixed.core base hb
local notation "normalization" => coframes.normalize base hb


def basePath (i : ChartIndex) (p : ℝ → (collarCore).TotalSpace) (r : ℝ) : ℝ × VectorSpace :=
  inChart (coframes.chart i) (p r).proj

def linePath (i : ChartIndex) (p : ℝ → (collarCore).TotalSpace) (r : ℝ) : Circle :=
  determinantCharacter V (((collarCore).localTriv i (p r)).2)

def horizontal (i : ChartIndex) (p : ℝ → (collarCore).TotalSpace) (s : ℝ) : Prop :=
  HorizontalAt (coframes.connectionForm i) (coframes.basePath base hb i p) (coframes.linePath base hb i p) s

local notation "basePath" => coframes.basePath base hb
local notation "horizontalLift" => coframes.horizontal base hb
local notation "H₁" => coframes.fixed.horizontal base hb

theorem normalize_horizontal (i : ChartIndex) (p : ℝ → (collarCore).TotalSpace) {s : ℝ}
    (hp : (p s).proj.2 ∈ cover i) (hc : ContinuousAt (fun r => (p r).proj.2) s) :
    H₁ i (normalization ∘ p) s ↔ horizontalLift i p s := by
  refine horizontalAt_congr (A := coframes.connectionForm i) (p := basePath i p) EventuallyEq.rfl ?_
  filter_upwards [hc.preimage_mem_nhds ((coframes.isOpen i).mem_nhds hp)] with r hr
  exact coframes.normalize_line base hb i (p r) hr

theorem normalize_symm_horizontal (i : ChartIndex) (p : ℝ → (fixedCore).TotalSpace) {s : ℝ}
    (hp : (p s).proj.2 ∈ cover i) (hc : ContinuousAt (fun r => (p r).proj.2) s) :
    horizontalLift i ((normalization).symm ∘ p) s ↔ H₁ i p s := by
  rw [← normalize_horizontal coframes base hb i ((normalization).symm ∘ p) hp hc]
  simp only [Function.comp_def, Homeomorph.apply_symm_apply]

theorem horizontal_overlap (i j : ChartIndex) (p : ℝ → (collarCore).TotalSpace) {s : ℝ}
    (h : (p s).proj.2 ∈ cover i ∩ cover j) (hp : ContinuousAt (fun r => (p r).proj) s)
    (hi : DifferentiableAt ℝ (basePath i p) s) (hj : DifferentiableAt ℝ (basePath j p) s) :
    horizontalLift i p s ↔ horizontalLift j p s := by
  rw [← normalize_horizontal coframes base hb i p h.1 hp.snd,
      ← normalize_horizontal coframes base hb j p h.2 hp.snd]
  exact coframes.fixed.horizontal_overlap base hb i j h hp hi hj

end Wormholes.PinPlus.PinC.TimeDependentCoframes
