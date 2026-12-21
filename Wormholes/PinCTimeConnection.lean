module

public import Wormholes.PinCTimeEquiv

/-!
# The connection on the complex determinant line in the product coordinates

Infinitesimal time symmetry and local reflection are used only
for the gauge field. No temporal gauge choice or time independence
of the original line transition functions is assumed.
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

def Symmetric : Prop :=
  ∀ i, InfinitesimalGaugeSymmetry (c.connectionForm i) (c.chart i).target b

variable {c} in
theorem Symmetric.curvature (h : c.Symmetric) (i : ChartIndex) :
    StaticCurvature (c.connectionForm i) (c.chart i).target b :=
  (h i).staticCurvature (c.smooth i) (c.chart i).open_target c.width

theorem connection_in_product (h : c.Symmetric) (i : ChartIndex) {p : Times b × M}
    (hp : p.2 ∈ cover i) :
    c.connectionForm i (inChart (c.chart i) p) -
        fderiv ℝ (temporalPrimitive (c.connectionForm i)) (inChart (c.chart i) p) =
      slicePotential (c.connectionForm i) (inChart (c.chart i) p) :=
  temporalGauge_eq_slice (c.chart i).open_target (c.smooth i) (h.curvature i)
    p.1.property (c.chart_mem i hp)

def sliceLine (i : ChartIndex) (p : (collarCore).TotalSpace) : Circle :=
  determinantCharacter V (((sliceCore).localTriv i (productCoordinates p).2).2)

theorem line_multiplier (i : ChartIndex) (p : Times b × M) :
    determinantCharacter V (c.multiplier i p) = Circle.exp (c.angle i p) :=
  congrArg Prod.snd (project_phaseLift (c.angle i p))

theorem sliceLine_eq (i : ChartIndex) (p : (collarCore).TotalSpace) (hp : p.proj.2 ∈ cover i) :
    c.sliceLine base hb i p =
      Circle.exp (c.angle i p.proj) * determinantCharacter V (((collarCore).localTriv i p).2) := by
  rw [sliceLine, toProduct_local c base hb i p hp]
  exact (map_mul _ _ _).trans (congrArg (· * _) (c.line_multiplier i p.proj))

theorem line_transport (i : ChartIndex) (p q : (collarCore).TotalSpace) (hp : p.proj.2 ∈ cover i)
    (hq : q.proj.2 ∈ cover i) (he : c.sliceLine base hb i q = c.sliceLine base hb i p) :
    determinantCharacter V (((collarCore).localTriv i q).2) =
      timePhase (c.connectionForm i) (inChart (c.chart i) p.proj) (inChart (c.chart i) q.proj) *
        determinantCharacter V (((collarCore).localTriv i p).2) := by
  rw [c.sliceLine_eq base hb i p hp, c.sliceLine_eq base hb i q hq] at he
  apply mul_left_cancel (a := Circle.exp (c.angle i q.proj))
  rw [he, ← mul_assoc]
  have hu : Circle.exp (c.angle i q.proj) *
      timePhase (c.connectionForm i) (inChart (c.chart i) p.proj) (inChart (c.chart i) q.proj) =
        Circle.exp (c.angle i p.proj) := by
    rw [timePhase, ← Circle.exp_add, angle, angle, add_sub_cancel]
  rw [hu]

theorem parallelTransportTo_sliceLine (i : ChartIndex) (p : (collarCore).TotalSpace) (t : Times b) :
    c.sliceLine base hb i (c.parallelTransportTo base hb p t) = c.sliceLine base hb i p := by
  rw [sliceLine, toProduct_parallelTransportTo]
  rfl

theorem parallelTransportTo_line (i : ChartIndex) (p : (collarCore).TotalSpace) (t : Times b)
    (hp : p.proj.2 ∈ cover i) :
    determinantCharacter V (((collarCore).localTriv i (c.parallelTransportTo base hb p t)).2) =
      timePhase (c.connectionForm i) (inChart (c.chart i) p.proj) (t.val,c.chart i p.proj.2) *
        determinantCharacter V (((collarCore).localTriv i p).2) :=
  c.line_transport base hb i p _ hp hp (c.parallelTransportTo_sliceLine base hb i p t)

theorem parallelTransportTo_frame (i : ChartIndex) (p : (collarCore).TotalSpace) (t : Times b)
    (hp : p.proj.2 ∈ cover i) :
    frame V (((collarCore).localTriv i (c.parallelTransportTo base hb p t)).2) =
      frame V (((collarCore).localTriv i p).2) := by
  rw [parallelTransportTo_local c base hb i p t hp]
  simp only [multiplier, phaseLift, map_mul, map_inv, frame_phase, inv_one, one_mul]

end Wormholes.PinPlus.PinC.Tube
