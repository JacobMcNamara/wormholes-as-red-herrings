module

public import Wormholes.PinCCoframeTangent
public import Wormholes.PinCCoframeShift

/-!
# The time reflection on the original coupled bundle

In time-dependent frames the reflection intertwines translations with reversed
translations. It preserves the determinant connection and acts on the
tangent coordinates by the derivative of the base reflection.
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
local notation "coframeAction" => coframes.act base hb
local notation "normalization" => coframes.normalize base hb

local notation "basePath" => coframes.basePath base hb
local notation "horizontalLift" => coframes.horizontal base hb
local notation "coordinates" => coframes.coordinates base hb

open Submodule Tube
open scoped Manifold

variable {E' H : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H] {smoothModel : ModelWithCorners ℝ E' H} [ChartedSpace H M]
  {DetLine : Type*} [NormedAddCommGroup DetLine] [InnerProductSpace ℝ DetLine]
  (unitVector : DetLine) (hd : ‖unitVector‖ = 1) (hL : Module.finrank ℝ DetLine = 1)
  (unitDet : UnitDetSection smoothModel (coframes.fixed.slice.map (frame V)) DetLine)
  (unitNormal : UnitNormal smoothModel (coframes.fixed.slice.map (frame V)))

local notation "R'" => coframes.fixed.reflect base hb unitVector hd hL unitDet unitNormal
local notation "τ" => coframes.shift base hb
local notation "σ" => coframes.fixed.shift base hb


def reflect : (collarCore).TotalSpace ≃ₜ (collarCore).TotalSpace :=
  ((normalization).trans (R')).trans (normalization).symm

local notation "reflectionMap" => coframes.reflect base hb unitVector hd hL unitDet unitNormal

theorem normalize_reflect (p : (collarCore).TotalSpace) : normalization (reflectionMap p) =
    R' (normalization p) :=
  (normalization).apply_symm_apply _

theorem reflect_proj (p : (collarCore).TotalSpace) :
    (reflectionMap p).proj = (negateTime b p.proj.1,p.proj.2) := rfl

theorem reflect_act (p : (collarCore).TotalSpace) (g : pinC V) : reflectionMap (coframeAction p g) =
    coframeAction (reflectionMap p) g := by
  apply (normalization).injective
  rw [normalize_reflect, normalize_act, normalize_act, normalize_reflect,
    Tube.reflect_act]

theorem reflect_coordinates (hn : coframes.TimeNormal unitNormal) (i : ChartIndex) (p : (collarCore).TotalSpace)
    (hp : p.proj.2 ∈ cover i) (r : ℝ) (v : VectorSpace) : coordinates i (reflectionMap p) (-r,v) = coordinates i p (r,v) := by
  apply (coframes.tangent_iff base hb unitNormal hn i p (reflectionMap p) hp rfl).mpr _ r v
  rw [normalize_reflect]
  exact coframes.fixed.reflect_frame base hb unitVector hd hL unitDet unitNormal i (normalization p) hp

theorem reflect_line (i : ChartIndex) (p : (collarCore).TotalSpace) (hp : p.proj.2 ∈ cover i) :
    determinantCharacter V (((collarCore).localTriv i (reflectionMap p)).2) =
      timePhase (coframes.connectionForm i) (p.proj.1.val,coframes.chart i p.proj.2)
        (-p.proj.1.val,coframes.chart i p.proj.2) *
        determinantCharacter V (((collarCore).localTriv i p).2) := by
  rw [← normalize_line coframes base hb i (reflectionMap p) hp, ← normalize_line coframes base hb i p hp,
    normalize_reflect]
  exact coframes.fixed.reflect_line base hb unitVector hd hL unitDet unitNormal i (normalization p) hp

theorem reflect_horizontal (h : coframes.Symmetric) (i : ChartIndex) (p : ℝ → (collarCore).TotalSpace)
    {s : ℝ} (hp : (p s).proj.2 ∈ cover i) (hc : ContinuousAt (fun r => (p r).proj.2) s)
    (hdp : DifferentiableAt ℝ (basePath i p) s) :
    horizontalLift i (reflectionMap ∘ p) s ↔ horizontalLift i p s := by
  rw [← normalize_horizontal coframes base hb i (reflectionMap ∘ p) hp hc, ← normalize_horizontal coframes
    base hb i p hp hc]
  have he : normalization ∘ (reflectionMap ∘ p) = fun r => R' ((normalization ∘ p) r) :=
    funext fun r => coframes.normalize_reflect base hb unitVector hd hL unitDet unitNormal (p r)
  rw [he]
  exact coframes.fixed.reflect_horizontal base hb unitVector hd hL unitDet unitNormal h i (normalization ∘
    p) hp hc hdp

theorem shift_horizontal (h : coframes.Symmetric) (i : ChartIndex) (p : ℝ → (collarCore).TotalSpace) (a : ℝ)
    {s : ℝ} (hp : (p s).proj.2 ∈ cover i) (hc : ContinuousAt (fun r => (p r).proj.2) s)
    (hdp : DifferentiableAt ℝ (basePath i p) s) (hs : p s ∈ (τ a).source) :
    horizontalLift i (τ a ∘ p) s ↔ horizontalLift i p s := by
  rw [← normalize_horizontal coframes base hb i (τ a ∘ p) hp hc, ← normalize_horizontal coframes base hb i
    p hp hc]
  have he : normalization ∘ (τ a ∘ p) = fun r => σ a ((normalization ∘ p) r) :=
    funext fun r => coframes.normalize_shift base hb a (p r)
  rw [he]
  exact coframes.fixed.shift_horizontal base hb h i (normalization ∘ p) a hp hc hdp hs

theorem reflect_shift_source (a : ℝ) (p : (collarCore).TotalSpace) :
    reflectionMap p ∈ (τ (-a)).source ↔ p ∈ (τ a).source :=
  coframes.fixed.reflect_shift_source base hb unitVector hd hL unitDet unitNormal a (normalization p)

theorem reflect_shift (a : ℝ) (p : (collarCore).TotalSpace) (hp : p ∈ (τ a).source) :
    reflectionMap (τ a p) = τ (-a) (reflectionMap p) := by
  apply (normalization).injective
  rw [normalize_shift, normalize_reflect, normalize_reflect, normalize_shift]
  exact coframes.fixed.reflect_shift base hb unitVector hd hL unitDet unitNormal a (normalization p) hp

theorem reflect_square (p : (collarCore).TotalSpace) : reflectionMap (reflectionMap p) = p := by
  apply (normalization).injective
  rw [normalize_reflect, normalize_reflect, Tube.reflect_square]

theorem reflect_both_eq_id (p : (collarCore).TotalSpace) :
    coframes.reflect base hb unitVector hd hL unitDet.opposite unitNormal.opposite (reflectionMap p) = p := by
  apply (normalization).injective
  rw [normalize_reflect, normalize_reflect, Tube.reflect_both_eq_id]

theorem reflect_conjugate_eq_deck (p : (collarCore).TotalSpace) :
    coframes.reflect base hb unitVector hd hL unitDet.opposite unitNormal (reflectionMap p) =
      coframeAction p (deck V) := by
  apply (normalization).injective
  rw [normalize_reflect, normalize_reflect, normalize_act, Tube.reflect_conjugate_eq_deck]

end Wormholes.PinPlus.PinC.TimeDependentCoframes
