module

public import Wormholes.PinCCoframeRecognition

/-!
# Transport to the central slice from the original coframes

The coframe normalization and the horizontal line transport combine
to a single equivariant homeomorphism. The local formula retains the
order of multiplication, and is the identity at the central slice.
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

variable (base : M → ChartIndex) (hb : ∀ x, x ∈ cover (base x))

local notation "collarCore" => coframes.core base hb
local notation "sliceCore" => coframes.fixed.sliceCore base hb
local notation "coframeAction" => coframes.act base hb
local notation "normalization" => coframes.normalize base hb


def toSlice (i : ChartIndex) (p : Times b × M) : pinC V := coframes.fixed.multiplier i p * coframes.gauge i p

theorem toSlice_continuous (i : ChartIndex) : ContinuousOn (coframes.toSlice i) (tubeSets cover b i) :=
  (coframes.fixed.multiplier_continuous i).mul (coframes.continuous_gauge i)

theorem toSlice_start (i : ChartIndex) {x : M} (hx : x ∈ cover i) : coframes.toSlice i (z₀,x) = 1 := by
  rw [toSlice, coframes.gauge_start i x hx, mul_one]
  exact coframes.fixed.multiplier_start i x

theorem toSlice_frame (i : ChartIndex) (p : Times b × M) (hp : p.2 ∈ cover i) (u : ℝ × VectorSpace) :
    frame V (coframes.toSlice i p) (coframes.coframeAt i p u) = coframes.coframeAt i (z₀,p.2) u := by
  rw [toSlice, map_mul, Tube.multiplier, phaseLift, frame_phase, one_mul]
  exact coframes.gauge_frame i p hp u

theorem toSlice_line (i : ChartIndex) (p : Times b × M) :
    determinantCharacter V (coframes.toSlice i p) = Circle.exp (coframes.fixed.angle i p) := by
  rw [toSlice, map_mul, gauge_line, mul_one, Tube.line_multiplier]

theorem toSlice_overlap (i j : ChartIndex) (p : Times b × M) (hp : p.2 ∈ cover i ∩ cover j) :
    coframes.fixed.slice.transition i j p.2 * coframes.toSlice i p =
      coframes.toSlice j p * coframes.atlas.transition i j p := by
  rw [toSlice, toSlice, ← mul_assoc]
  have he := coframes.fixed.multiplier_overlap i j p hp
  change coframes.fixed.slice.transition i j p.2 * coframes.fixed.multiplier i p =
    coframes.fixed.multiplier j p * coframes.fixedAtlas.transition i j p at he
  rw [he, mul_assoc, coframes.atlas.changeGauge_intertwine coframes.gauge i j p hp, mul_assoc]

def product : (collarCore).TotalSpace ≃ₜ Times b × (sliceCore).TotalSpace :=
  (normalization).trans (coframes.fixed.toProduct base hb)

local notation "Ψ" => coframes.product base hb

theorem product_proj (p : (collarCore).TotalSpace) : ((Ψ p).1,(Ψ p).2.proj) = p.proj := rfl

theorem product_local (i : ChartIndex) (p : (collarCore).TotalSpace) (hp : p.proj.2 ∈ cover i) :
    (sliceCore).localTriv i (Ψ p).2 =
      (p.proj.2, coframes.toSlice i p.proj * ((collarCore).localTriv i p).2) := by
  change (sliceCore).localTriv i (coframes.fixed.toProduct base hb (normalization p)).2 = _
  rw [coframes.fixed.toProduct_local base hb i (normalization p) hp, normalize_local coframes base hb i p hp,
    toSlice, mul_assoc]
  rfl

theorem product_apply (p : (collarCore).TotalSpace) :
    Ψ p = (p.proj.1,⟨p.proj.2, coframes.toSlice (base p.proj.2) p.proj * (show pinC V from p.snd)⟩) := by
  rw [toSlice, mul_assoc]
  rfl

theorem product_center (p : (sliceCore).TotalSpace) : Ψ (coframes.center base hb p) = (z₀,p) := by
  change coframes.fixed.toProduct base hb (normalization (coframes.center base hb p)) = _
  rw [normalize_center, Tube.center, Homeomorph.apply_symm_apply]

theorem product_act (p : (collarCore).TotalSpace) (g : pinC V) :
    Ψ (coframeAction p g) = ((Ψ p).1,coframes.fixed.sliceAct base hb (Ψ p).2 g) := by
  change coframes.fixed.toProduct base hb (normalization (coframeAction p g)) = _
  rw [normalize_act, Tube.toProduct_act]
  rfl

theorem product_shift (a : ℝ) (p : (collarCore).TotalSpace) :
    Ψ (coframes.shift base hb a p) = (realTime coframes.width (p.proj.1.val+a),(Ψ p).2) := by
  change coframes.fixed.toProduct base hb (normalization (coframes.shift base hb a p)) = _
  rw [normalize_shift, Tube.toProduct_shift]
  rfl

open scoped Manifold

variable {E' H : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H] {smoothModel : ModelWithCorners ℝ E' H} [ChartedSpace H M]
  {DetLine : Type*} [NormedAddCommGroup DetLine] [InnerProductSpace ℝ DetLine]
  (unitVector : DetLine) (hd : ‖unitVector‖ = 1) (hL : Module.finrank ℝ DetLine = 1)
  (unitDet : UnitDetSection smoothModel (coframes.fixed.slice.map (frame V)) DetLine)
  (unitNormal : UnitNormal smoothModel (coframes.fixed.slice.map (frame V)))

theorem product_reflect (p : (collarCore).TotalSpace) :
    Ψ (coframes.reflect base hb unitVector hd hL unitDet unitNormal p) = (Tube.negateTime b (Ψ p).1,
      bundleRho coframes.fixed.slice coframes.isOpen base hb coframes.fixed.sliceContinuous unitVector hd
        hL unitDet unitNormal (Ψ p).2) := by
  change coframes.fixed.toProduct base hb (normalization (coframes.reflect base hb unitVector hd hL unitDet
    unitNormal p)) = _
  rw [normalize_reflect, Tube.toProduct_reflect]
  rfl

end Wormholes.PinPlus.PinC.TimeDependentCoframes
