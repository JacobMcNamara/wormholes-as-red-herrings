module

public import Wormholes.PinCCoframeInitial
public import Wormholes.PinCCoframeGerm
public import Wormholes.PinCTimeRecognition

/-!
# Uniqueness and recognition of a lift in time-dependent coframes

The normalized problem has a unique solution. The original problem
is stated in terms of the tangent coordinates, parallelism, principal
action and the oriented initial condition of the given bundle.
Transport to the slice germ is compatible with normalization.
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
local notation "fixedCore" => coframes.fixed.core base hb
local notation "sliceCore" => coframes.fixed.sliceCore base hb
local notation "normalization" => coframes.normalize base hb


open Submodule Tube
open scoped Manifold

variable {E' H : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H] {smoothModel : ModelWithCorners ℝ E' H} [ChartedSpace H M]
  {DetLine : Type*} [NormedAddCommGroup DetLine] [InnerProductSpace ℝ DetLine]
  (unitVector : DetLine) (hd : ‖unitVector‖ = 1) (hL : Module.finrank ℝ DetLine = 1)
  (unitDet : UnitDetSection smoothModel (coframes.fixed.slice.map (frame V)) DetLine)
  (unitNormal : UnitNormal smoothModel (coframes.fixed.slice.map (frame V)))

local notation "R'" => coframes.fixed.reflect base hb unitVector hd hL unitDet unitNormal
local notation "reflectionMap" => coframes.reflect base hb unitVector hd hL unitDet unitNormal

open Wormholes.Spatial.Germ
local notation "zeroSlice" => coframes.zeroSlice base hb
local notation "γ" => coframes.germ base hb
local notation "rhoGerm₀" => rhoGerm coframes.fixed.slice coframes.isOpen base hb coframes.fixed.sliceContinuous
  unitVector hd hL unitDet unitNormal


theorem reflect_unique (h : coframes.Symmetric) (hn : coframes.TimeNormal unitNormal)
    {F : (collarCore).TotalSpace → (collarCore).TotalSpace} (hf : coframes.IsReflection base hb unitVector
      unitDet unitNormal F) :
    F = ⇑(reflectionMap) := by
  have he := coframes.fixed.reflect_unique base hb unitVector hd hL unitDet unitNormal h
    (coframes.normalize_isReflection base hb unitVector unitDet unitNormal hn hf)
  funext p
  apply (normalization).injective
  rw [normalize_reflect, ← he]
  simp only [Function.comp_apply, Homeomorph.symm_apply_apply]

include hd hL in
theorem existsUnique_reflection (h : coframes.Symmetric) (hn : coframes.TimeNormal unitNormal) :
    ∃! F, coframes.IsReflection base hb unitVector unitDet unitNormal F :=
  ⟨reflectionMap, coframes.reflect_isReflection base hb unitVector hd hL unitDet unitNormal h hn,
    fun _ hf => coframes.reflect_unique base hb unitVector hd hL unitDet unitNormal h hn hf⟩

include hd hL in
theorem existsUnique_timeReflection (h : coframes.Symmetric)
    (hs : ∀ i, ContMDiffOn smoothModel 𝓘(ℝ, V) ∞ (fun x => coframes.coframeAt i (z₀,x) (1,0)) (cover i)) :
    ∃! F, coframes.IsReflection base hb unitVector unitDet (coframes.sliceNormal coframes.fixed.slice
      coframes.fixed_slice hs) F :=
  coframes.existsUnique_reflection base hb unitVector hd hL unitDet _ h (coframes.timeNormal_slice hs)

theorem reflect_zeroSlice (p : (collarCore).TotalSpace) : reflectionMap p ∈ zeroSlice ↔ p ∈ zeroSlice :=
  coframes.fixed.reflect_zeroSlice base hb unitVector hd hL unitDet unitNormal (normalization p)

theorem transport_reflectGerm :
    Arrow.transport (γ) (coframes.zeroSliceArrow base hb (reflectionMap)
      (coframes.reflect_zeroSlice base hb unitVector hd hL unitDet unitNormal)) = rhoGerm₀ := by
  rw [transport_zeroSliceArrow]
  have he : (((normalization).symm.trans (reflectionMap)).trans (normalization)) = R' := by
    apply Homeomorph.ext
    intro p
    change normalization (reflectionMap ((normalization).symm p)) = _
    rw [normalize_reflect, Homeomorph.apply_symm_apply]
  have hall (F : (fixedCore).TotalSpace ≃ₜ (fixedCore).TotalSpace) (hF : ∀ p,
      F p ∈ coframes.fixed.zeroSlice base hb ↔ p ∈ coframes.fixed.zeroSlice base hb) (e : F = R') :
      Arrow.transport (coframes.fixed.germ base hb) (coframes.fixed.zeroSliceArrow base hb F hF) = rhoGerm₀ := by
    subst F
    exact coframes.fixed.transport_reflectGerm base hb unitVector hd hL unitDet unitNormal
  exact hall _ _ he

def HasReflectionLift (g : Arrow (zero (sliceCore).TotalSpace) (zero (sliceCore).TotalSpace)) : Prop :=
  ∃ F : (collarCore).TotalSpace ≃ₜ (collarCore).TotalSpace,
    ∃ hF : ∀ p, F p ∈ zeroSlice ↔ p ∈ zeroSlice, coframes.IsReflection base hb unitVector unitDet unitNormal F ∧
      Arrow.transport (γ) (coframes.zeroSliceArrow base hb F hF) = g

theorem hasReflectionLift_iff (h : coframes.Symmetric) (hn : coframes.TimeNormal unitNormal)
    (g : Arrow (zero (sliceCore).TotalSpace) (zero (sliceCore).TotalSpace)) :
    coframes.HasReflectionLift base hb unitVector unitDet unitNormal g ↔ g = rhoGerm₀ := by
  constructor
  · rintro ⟨F,hF,hf,rfl⟩
    have he : F = reflectionMap :=
      Homeomorph.ext (congrFun (coframes.reflect_unique base hb unitVector hd hL unitDet unitNormal h hn hf))
    subst F
    exact coframes.transport_reflectGerm base hb unitVector hd hL unitDet unitNormal
  · rintro rfl
    exact ⟨reflectionMap, coframes.reflect_zeroSlice base hb unitVector hd hL unitDet unitNormal,
      coframes.reflect_isReflection base hb unitVector hd hL unitDet unitNormal h hn,
      coframes.transport_reflectGerm base hb unitVector hd hL unitDet unitNormal⟩

include hd hL in
theorem fixed_lift_iff (h : coframes.Symmetric) (hn : coframes.TimeNormal unitNormal)
    (g : Arrow (zero (sliceCore).TotalSpace) (zero (sliceCore).TotalSpace)) :
    coframes.HasReflectionLift base hb unitVector unitDet unitNormal g ↔ coframes.fixed.HasReflectionLift
      base hb unitVector unitDet unitNormal g :=
  (coframes.hasReflectionLift_iff base hb unitVector hd hL unitDet unitNormal h hn g).trans
    (coframes.fixed.hasReflectionLift_iff base hb unitVector hd hL unitDet unitNormal h g).symm

end Wormholes.PinPlus.PinC.TimeDependentCoframes
