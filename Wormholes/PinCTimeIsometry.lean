module

public import Wormholes.PinCTimeReflection
public import Wormholes.PinCTimeParallel
public import Wormholes.GermStaticMetric

/-!
# Reflection on the time-dependent bundle preserves the background

In the original charts the line acquires the phase of transport between
the two opposite times. In the frame directions the same map acts by
the geometric reflection for the metric with its spatial lapse.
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
local notation "sliceCore" => c.sliceCore base hb
local notation "productCoordinates" => c.toProduct base hb

local notation "basePath" => c.basePath base hb
local notation "horizontalLift" => c.horizontal base hb
local notation "Y" => c.sliceLine base hb

variable {E' H : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H] {smoothModel : ModelWithCorners ℝ E' H} [ChartedSpace H M]
  {DetLine : Type*} [NormedAddCommGroup DetLine] [InnerProductSpace ℝ DetLine]
  (unitVector : DetLine) (hd : ‖unitVector‖ = 1) (hL : Module.finrank ℝ DetLine = 1)
  (unitDet : UnitDetSection smoothModel (c.slice.map (frame V)) DetLine) (unitNormal : UnitNormal smoothModel
    (c.slice.map (frame V)))

local notation "bundleReflection" => bundleRho c.slice c.isOpen base hb c.sliceContinuous unitVector hd hL
  unitDet unitNormal
local notation "reflectionMap" => c.reflect base hb unitVector hd hL unitDet unitNormal

open Submodule

theorem reflect_sliceLine (i : ChartIndex) (p : (collarCore).TotalSpace) (hp : p.proj.2 ∈ cover i) :
    Y i (reflectionMap p) = Y i p := by
  rw [sliceLine, toProduct_reflect]
  change determinantCharacter V (((sliceCore).localTriv i (bundleReflection (productCoordinates p).2)).2) = _
  rw [bundleRho_local c.slice c.isOpen base hb c.sliceContinuous unitVector hd hL unitDet unitNormal i
    (productCoordinates p).2 hp]
  have he : determinantCharacter V (localReflection c.slice unitVector hd hL unitDet unitNormal i p.proj.2) =
    1 :=
    congrArg Prod.snd (localReflection_project c.slice unitVector hd hL unitDet unitNormal i p.proj.2 hp)
  change determinantCharacter V (localReflection c.slice unitVector hd hL unitDet unitNormal i p.proj.2 *
    ((sliceCore).localTriv i (productCoordinates p).2).2) = _
  rw [map_mul, he, one_mul]
  rfl

theorem reflect_line (i : ChartIndex) (p : (collarCore).TotalSpace) (hp : p.proj.2 ∈ cover i) :
    determinantCharacter V (((collarCore).localTriv i (reflectionMap p)).2) =
      timePhase (c.connectionForm i) (p.proj.1.val,c.chart i p.proj.2) (-p.proj.1.val,c.chart i p.proj.2) *
        determinantCharacter V (((collarCore).localTriv i p).2) :=
  c.line_transport base hb i p _ hp hp (c.reflect_sliceLine base hb unitVector hd hL unitDet unitNormal i p hp)

theorem reflect_horizontal (h : c.Symmetric) (i : ChartIndex) (p : ℝ → (collarCore).TotalSpace)
    {s : ℝ} (hp : (p s).proj.2 ∈ cover i) (hc : ContinuousAt (fun r => (p r).proj.2) s)
    (hdp : DifferentiableAt ℝ (basePath i p) s) :
    horizontalLift i (fun r => reflectionMap (p r)) s ↔ horizontalLift i p s := by
  have hu : ∀ᶠ r in 𝓝 s, (p r).proj.2 ∈ cover i := hc ((c.isOpen i).mem_nhds hp)
  have hq : DifferentiableAt ℝ (basePath i (fun r => reflectionMap (p r))) s := hdp.fst.neg.prodMk hdp.snd
  exact (c.horizontal_iff_slice base hb h i hdp hq hu (Eventually.of_forall fun _ => rfl)
    (hu.mono fun r hr => c.reflect_sliceLine base hb unitVector hd hL unitDet unitNormal i (p r) hr)).symm

theorem reflect_frame (i : ChartIndex) (p : (collarCore).TotalSpace) (hp : p.proj.2 ∈ cover i) :
    frame V (((collarCore).localTriv i (reflectionMap p)).2) =
      (ℝ ∙ unitNormal.coord i p.proj.2)ᗮ.reflection * frame V (((collarCore).localTriv i p).2) := by
  rw [reflect_local c base hb unitVector hd hL unitDet unitNormal i p hp]
  simp only [multiplier, phaseLift, map_mul, map_inv, frame_phase, inv_one, one_mul,
    localReflection_frame c.slice unitVector hd hL unitDet unitNormal i p.proj.2 hp]

theorem reflect_frame_metric (i : ChartIndex) (p : (collarCore).TotalSpace) (hp : p.proj.2 ∈ cover i)
    (m : StaticMetric (cover i) b VectorSpace) (C : (ℝ × VectorSpace) ≃ₗ[ℝ] V)
    (hC : ∀ u v, inner ℝ (C u) (C v) = m.spacetimeMetric p.proj.1.val p.proj.2 u v)
    (hn : unitNormal.coord i p.proj.2 = lapseNormal C (m.lapse p.proj.2)) (r : ℝ) (v : VectorSpace) :
    frame V (((collarCore).localTriv i (reflectionMap p)).2)
      ((frame V (((collarCore).localTriv i p).2)).symm (C (r,v))) = C (-r,v) := by
  rw [reflect_frame c base hb unitVector hd hL unitDet unitNormal i p hp, hn]
  change (ℝ ∙ lapseNormal C (m.lapse p.proj.2))ᗮ.reflection
    (frame V (((collarCore).localTriv i p).2)
      ((frame V (((collarCore).localTriv i p).2)).symm (C (r,v)))) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact m.frame_reflection hp p.proj.1.property C hC r v

end Wormholes.PinPlus.PinC.Tube
