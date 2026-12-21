module

public import Wormholes.PinCStripBundle
public import Wormholes.PinCStripChain

/-!
# Transformation of the original geometric data

The bundle map covers the differential on tangent coordinates, is
isometric, and preserves the connection on the complex determinant line on all curves
through an overlap. The time and spatial variables can both move.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.TimeDependentCoframes.StripMap

open Filter
open scoped Topology

open Wormholes.Spatial.Germ.Cylinder
open Set
open scoped ContDiff

variable {V M VectorSpace ChartIndex M' E' J' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Nontrivial V] [FiniteDimensional ℝ V] [TopologicalSpace M] [TopologicalSpace M']
  [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {b b' : ℝ} {cover : ChartIndex → Set M} {U' : J' → Set M'}
  {coframes : TimeDependentCoframes V VectorSpace cover b} {coframes' : TimeDependentCoframes V E' U' b'}
    {h : b ≤ b'} {f : M → M'}
  (d : StripMap coframes coframes' h f)

local notation "stripMap" => stripBase h f
local notation "a₀" => d.atlas.change

variable (base : M → ChartIndex) (hb : ∀ x, x ∈ cover (base x))
  (base' : M' → J') (hb' : ∀ y, y ∈ U' (base' y))

local notation "collarCore" => coframes.core base hb
local notation "onTimeStrip" => d.onStrip base hb base' hb'


def derivative (i : ChartIndex) (j : J') (x : M) (u : ℝ × VectorSpace) : ℝ × E' :=
  (u.1, fderiv ℝ (coframes'.chart j ∘ f ∘ (coframes.chart i).symm) (coframes.chart i x) u.2)

theorem onStrip_coordinates (i : ChartIndex) (j : J') (p : (collarCore).TotalSpace)
    (hx : p.proj.2 ∈ cover i) (hy : f p.proj.2 ∈ U' j) (u : ℝ × VectorSpace) :
    coframes'.coordinates base' hb' j (onTimeStrip p) (derivative (coframes := coframes) (coframes' :=
      coframes') (f := f) i j p.proj.2 u) =
      coframes.coordinates base hb i p u := by
  unfold coordinates
  apply (LinearIsometryEquiv.symm_apply_eq _).mpr
  rw [d.onStrip_local base hb base' hb' i j p hx hy]
  simp only [map_mul, comp_frame, LinearIsometryEquiv.apply_symm_apply]
  exact (d.tangent i j p.proj hx hy u.1 u.2).symm

include d in
theorem metric (i : ChartIndex) (j : J') (p : Times b × M) (hx : p.2 ∈ cover i) (hy : f p.2 ∈ U' j)
    (u v : ℝ × VectorSpace) :
    (coframes'.metric j).spacetimeMetric p.1.val (f p.2)
      (derivative (coframes := coframes) (coframes' := coframes') (f := f) i j p.2 u)
      (derivative (coframes := coframes) (coframes' := coframes') (f := f) i j p.2 v) =
      (coframes.metric i).spacetimeMetric p.1.val p.2 u v := by
  have he := (frame V (a₀ i j p)).inner_map_map (coframes.coframeAt i p u) (coframes.coframeAt i p v)
  obtain ⟨r,w⟩ := u
  obtain ⟨s,z⟩ := v
  rw [d.tangent i j p hx hy, d.tangent i j p hx hy, coframes.isometry i p hx,
    coframes'.isometry j (stripMap p) hy] at he
  exact he

theorem line_change (i : ChartIndex) (j : J') (p : ℝ → (collarCore).TotalSpace) (s : ℝ)
    (hx : (p s).proj.2 ∈ cover i) (hy : f (p s).proj.2 ∈ U' j) :
    coframes'.linePath base' hb' j (onTimeStrip ∘ p) s =
      determinantCharacter V (a₀ i j (p s).proj) * coframes.linePath base hb i p s := by
  unfold linePath
  rw [Function.comp_apply, d.onStrip_local base hb base' hb' i j (p s) hx hy]
  exact map_mul _ _ _

theorem onStrip_horizontal (i : ChartIndex) (j : J') (p : ℝ → (collarCore).TotalSpace) (s : ℝ)
    (hx : (p s).proj.2 ∈ cover i) (hy : f (p s).proj.2 ∈ U' j)
    (hp : ContinuousAt (fun r => (p r).proj) s)
    (hu : DifferentiableAt ℝ (coframes.basePath base hb i p) s) :
    coframes'.horizontal base' hb' j (onTimeStrip ∘ p) s ↔ coframes.horizontal base hb i p s := by
  let q := fun r => (p r).proj
  have hv : DifferentiableAt ℝ (coframes'.basePath base' hb' j (onTimeStrip ∘ p)) s :=
    (d.inChart_deriv i j q s _ hx hy hp hu.hasDerivAt).differentiableAt
  have hg := d.connection i j q s _ _ hx hy hp hu.hasDerivAt hv.hasDerivAt
  let z := fun r => determinantCharacter V (a₀ i j (p r).proj)
  have he : coframes'.linePath base' hb' j (onTimeStrip ∘ p) =ᶠ[𝓝 s]
      fun r => z r * coframes.linePath base hb i p r := by
    filter_upwards [hp.snd.preimage_mem_nhds ((coframes.isOpen i).mem_nhds hx),
      hp.snd.preimage_mem_nhds (((coframes'.isOpen j).preimage d.cont).mem_nhds hy)] with r hr hr'
    exact d.line_change base hb base' hb' i j p r hr hr'
  exact (horizontalAt_congr (A := coframes'.connectionForm j) (p := coframes'.basePath base' hb' j
    (onTimeStrip ∘ p))
    EventuallyEq.rfl he).trans (horizontal_change (A := coframes.connectionForm i)
      (B := coframes'.connectionForm j)
      (p := coframes.basePath base hb i p) (q := coframes'.basePath base' hb' j (onTimeStrip ∘ p)) (g := z) hg)

end Wormholes.PinPlus.PinC.TimeDependentCoframes.StripMap
