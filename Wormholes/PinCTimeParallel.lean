module

public import Wormholes.PinCTimeConnection
public import Wormholes.PinCTimeHorizontal

/-!
# The static gauge preserves horizontal curves

If the spatial coordinates and the line coordinates transported to
the central slice agree as germs, either path is horizontal exactly
when the other is. No equality of the orthogonal frames is needed.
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
local notation "linePath" => c.linePath base hb
local notation "horizontalLift" => c.horizontal base hb
local notation "sliceLine" => c.sliceLine base hb

theorem horizontal_of_slice (h : c.Symmetric) (i : ChartIndex) {p q : ℝ → (collarCore).TotalSpace}
    {s : ℝ} (hp : DifferentiableAt ℝ (basePath i p) s) (hq : DifferentiableAt ℝ (basePath i q) s)
    (hu : ∀ᶠ r in 𝓝 s, (p r).proj.2 ∈ cover i) (hx : ∀ᶠ r in 𝓝 s, (p r).proj.2 = (q r).proj.2)
    (he : ∀ᶠ r in 𝓝 s, sliceLine i (q r) = sliceLine i (p r)) (hz : horizontalLift i p s) :
      horizontalLift i q s := by
  have hv : (fun r => (basePath i p r).2) =ᶠ[𝓝 s] (fun r => (basePath i q r).2) := by
    filter_upwards [hx] with r hr
    exact congrArg (c.chart i) hr
  have hp' : HasDerivAt (fun r => (basePath i p r).2) (deriv (basePath i p) s).2 s :=
    (ContinuousLinearMap.snd ℝ ℝ VectorSpace).hasFDerivAt.comp_hasDerivAt s hp.hasDerivAt
  have hq' : HasDerivAt (fun r => (basePath i q r).2) (deriv (basePath i q) s).2 s :=
    (ContinuousLinearMap.snd ℝ ℝ VectorSpace).hasFDerivAt.comp_hasDerivAt s hq.hasDerivAt
  have hd : (deriv (basePath i p) s).2 = (deriv (basePath i q) s).2 :=
    (hp'.congr_of_eventuallyEq hv.symm).unique hq'
  have hp₀ := hu.self_of_nhds
  have hq₀ : (q s).proj.2 ∈ cover i := hx.self_of_nhds ▸ hp₀
  have hz' := timePhase_horizontal (c.chart i).open_target (c.smooth i)
    hp.hasDerivAt hq.hasDerivAt (c.inChart_mem i hp₀) (c.inChart_mem i hq₀)
    hv.eq_of_nhds hd (h.curvature i) (z := linePath i p) hz
  refine (horizontalAt_congr (A := c.connectionForm i) (p := basePath i q) (q := basePath i q)
    EventuallyEq.rfl ?_).mp hz'
  filter_upwards [hu, hx, he] with r hr hxr her
  exact (c.line_transport base hb i (p r) (q r) hr (hxr ▸ hr) her).symm

theorem horizontal_iff_slice (h : c.Symmetric) (i : ChartIndex) {p q : ℝ → (collarCore).TotalSpace}
    {s : ℝ} (hp : DifferentiableAt ℝ (basePath i p) s) (hq : DifferentiableAt ℝ (basePath i q) s)
    (hu : ∀ᶠ r in 𝓝 s, (p r).proj.2 ∈ cover i) (hx : ∀ᶠ r in 𝓝 s, (p r).proj.2 = (q r).proj.2)
    (he : ∀ᶠ r in 𝓝 s, sliceLine i (q r) = sliceLine i (p r)) : horizontalLift i p s ↔ horizontalLift i q s := by
  refine ⟨c.horizontal_of_slice base hb h i hp hq hu hx he,
    c.horizontal_of_slice base hb h i hq hp ?_ (hx.mono fun _ e => e.symm)
      (he.mono fun _ e => e.symm)⟩
  filter_upwards [hu, hx] with r hr hxr
  exact hxr ▸ hr

theorem parallelTransportTo_horizontal (h : c.Symmetric) (i : ChartIndex) (p : ℝ → (collarCore).TotalSpace)
    (t : ℝ → Times b) {s : ℝ} (hp : DifferentiableAt ℝ (basePath i p) s)
    (hu : ∀ᶠ r in 𝓝 s, (p r).proj.2 ∈ cover i)
    (ht : DifferentiableAt ℝ (fun r => (t r).val) s) :
    horizontalLift i (fun r => c.parallelTransportTo base hb (p r) (t r)) s ↔ horizontalLift i p s := by
  refine (c.horizontal_iff_slice base hb h i (q := fun r => c.parallelTransportTo base hb (p r)
    (t r)) hp ?_ hu (Eventually.of_forall (fun _ => rfl))
    (Eventually.of_forall (fun r => c.parallelTransportTo_sliceLine base hb i (p r) (t r)))).symm
  exact ht.prodMk hp.snd

end Wormholes.PinPlus.PinC.Tube
