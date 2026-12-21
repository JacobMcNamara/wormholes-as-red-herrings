module

public import Wormholes.PinCCoframeReflection
public import Wormholes.PinCTimeInitial

/-!
# Specifying the lift in unnormalized coordinates

At time zero the gauge fixes each point of the original fiber. Hence
the initial condition can be imposed there, only on oriented frames.
The test away from the center uses the actual tangent map and parallel
transport in the original chart gauges.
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

local notation "reflectionMap" => coframes.reflect base hb unitVector hd hL unitDet unitNormal

local notation "ι'" => coframes.fixed.center base hb
local notation "sliceAction" => coframes.fixed.sliceAct base hb
local notation "normalSection" => frameNormal coframes.fixed.slice coframes.isOpen base hb
  coframes.fixed.sliceContinuous unitNormal
local notation "O" => oriented coframes.fixed.slice coframes.isOpen base hb coframes.fixed.sliceContinuous
  unitVector unitDet


def center (p : (sliceCore).TotalSpace) : (collarCore).TotalSpace :=
  ⟨(z₀,p.proj),(show pinC V from p.snd)⟩

local notation "ι₀" => coframes.center base hb

theorem normalize_center (p : (sliceCore).TotalSpace) : normalization (ι₀ p) = ι' p := by
  obtain ⟨x,g⟩ := p
  exact (coframes.normalize_start base hb x g).trans (coframes.fixed.center_apply base hb x g).symm

theorem normalize_symm_center (p : (sliceCore).TotalSpace) : (normalization).symm (ι' p) = ι₀ p :=
  (normalization).symm_apply_eq.mpr (coframes.normalize_center base hb p).symm

structure IsReflection (F : (collarCore).TotalSpace → (collarCore).TotalSpace) : Prop where
  continuous : Continuous F
  proj : ∀ p, (F p).proj = (negateTime b p.proj.1,p.proj.2)
  equivariant : ∀ p g, F (coframeAction p g) = coframeAction (F p) g
  tangent : ∀ i p, p.proj.2 ∈ cover i → ∀ r v, coordinates i (F p) (-r,v) = coordinates i p (r,v)
  parallel : ∀ i (p : ℝ → (collarCore).TotalSpace) (s : ℝ), (p s).proj.2 ∈ cover i →
    ContinuousAt (fun r => (p r).proj.2) s → DifferentiableAt ℝ (basePath i p) s →
    horizontalLift i p s → horizontalLift i (F ∘ p) s
  initial : ∀ p ∈ O, F (ι₀ p) = ι₀ (sliceAction p (incl V (reflectionLift (normalSection p)
    (frameNormal_unit coframes.fixed.slice coframes.isOpen base hb coframes.fixed.sliceContinuous unitNormal
      p))))

theorem reflect_isReflection (h : coframes.Symmetric) (hn : coframes.TimeNormal unitNormal) :
    coframes.IsReflection base hb unitVector unitDet unitNormal (reflectionMap) where
  continuous := (reflectionMap).continuous
  proj := coframes.reflect_proj base hb unitVector hd hL unitDet unitNormal
  equivariant := coframes.reflect_act base hb unitVector hd hL unitDet unitNormal
  tangent := coframes.reflect_coordinates base hb unitVector hd hL unitDet unitNormal hn
  parallel i p _ hp hc hd' := (coframes.reflect_horizontal base hb unitVector hd hL unitDet unitNormal h i
    p hp hc hd').mpr
  initial p hp := by
    apply (normalization).injective
    rw [normalize_reflect, normalize_center, normalize_center]
    exact (coframes.fixed.reflect_isReflection base hb unitVector hd hL unitDet unitNormal h).initial p hp

theorem normalize_isReflection (hn : coframes.TimeNormal unitNormal) {F : (collarCore).TotalSpace →
    (collarCore).TotalSpace}
    (hf : coframes.IsReflection base hb unitVector unitDet unitNormal F) :
    coframes.fixed.IsReflection base hb unitVector unitDet unitNormal (normalization ∘ F ∘
      (normalization).symm) where
  continuous := (normalization).continuous.comp (hf.continuous.comp (normalization).symm.continuous)
  proj p := hf.proj ((normalization).symm p)
  equivariant p g := by
    simp only [Function.comp_apply, normalize_symm_act, hf.equivariant, normalize_act]
  on_frame i p hp := by
    let q := (normalization).symm p
    have he : (F q).proj.2 = q.proj.2 := by rw [hf.proj]
    have hh := (coframes.tangent_iff base hb unitNormal hn i q (F q) hp he).mp (hf.tangent i q hp)
    have hq : normalization q = p := (normalization).apply_symm_apply p
    rw [hq] at hh
    exact hh
  parallel i p s hp hc hdp hh := by
    let q := (normalization).symm ∘ p
    have hq : horizontalLift i q s := (coframes.normalize_symm_horizontal base hb i p hp hc).mpr hh
    have he : (fun r => (F (q r)).proj.2) = fun r => (p r).proj.2 :=
      funext fun r => by rw [hf.proj]; rfl
    have hp' : (F (q s)).proj.2 ∈ cover i := (congrFun he s).symm ▸ hp
    have hc' : ContinuousAt (fun r => (F (q r)).proj.2) s := he.symm ▸ hc
    exact (coframes.normalize_horizontal base hb i (F ∘ q) hp' hc').mpr
      (hf.parallel i q s hp hc hdp hq)
  initial p hp := by
    simp only [Function.comp_apply, normalize_symm_center, hf.initial p hp, normalize_center]

end Wormholes.PinPlus.PinC.TimeDependentCoframes
