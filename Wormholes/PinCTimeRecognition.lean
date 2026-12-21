module

public import Wormholes.PinCTimeCanonical
public import Wormholes.PinCTimeRhoIdentities
public import Wormholes.PinCBoundary

/-!
# Recognition of the three Hermitian arrows on coupled collars

Each input is tested by a representative on the time-dependent
bundle. The tests use the connection, geometric frame action and
oriented initial value. They do not prescribe a composite.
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


variable {E' H : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H] {smoothModel : ModelWithCorners ℝ E' H} [ChartedSpace H M]
  {DetLine : Type*} [NormedAddCommGroup DetLine] [InnerProductSpace ℝ DetLine]
  (unitVector : DetLine) (hd : ‖unitVector‖ = 1) (hL : Module.finrank ℝ DetLine = 1)
  (unitDet : UnitDetSection smoothModel (c.slice.map (frame V)) DetLine) (unitNormal : UnitNormal smoothModel
    (c.slice.map (frame V)))

local notation "reflectionMap" => c.reflect base hb unitVector hd hL unitDet unitNormal

open CategoryTheory Wormholes.Spatial.Germ

local notation "γ" => c.germ base hb
local notation "zeroSlice" => c.zeroSlice base hb
local notation "rhoGerm₀" => rhoGerm c.slice c.isOpen base hb c.sliceContinuous unitVector hd hL unitDet unitNormal

def HasReflectionLift (g : Arrow (zero (sliceCore).TotalSpace) (zero (sliceCore).TotalSpace)) : Prop :=
  ∃ F : (collarCore).TotalSpace ≃ₜ (collarCore).TotalSpace,
    ∃ hF : ∀ p, F p ∈ zeroSlice ↔ p ∈ zeroSlice, c.IsReflection base hb unitVector unitDet unitNormal F ∧
      Arrow.transport (γ) (c.zeroSliceArrow base hb F hF) = g

theorem hasReflectionLift_iff (h : c.Symmetric)
    (g : Arrow (zero (sliceCore).TotalSpace) (zero (sliceCore).TotalSpace)) :
    c.HasReflectionLift base hb unitVector unitDet unitNormal g ↔ g = rhoGerm₀ := by
  constructor
  · rintro ⟨F, hF, hf, rfl⟩
    have he : F = reflectionMap := Homeomorph.ext (congrFun (c.reflect_unique base hb unitVector hd hL unitDet
      unitNormal h hf))
    subst F
    exact c.transport_reflectGerm base hb unitVector hd hL unitDet unitNormal
  · rintro rfl
    exact ⟨reflectionMap, c.reflect_zeroSlice base hb unitVector hd hL unitDet unitNormal,
      c.reflect_isReflection base hb unitVector hd hL unitDet unitNormal h,
      c.transport_reflectGerm base hb unitVector hd hL unitDet unitNormal⟩

variable [FiniteDimensional ℝ DetLine]

def collar : PinCCollar V where
  VectorSpace := E'
  ModelSpace := H
  model := smoothModel
  Base := M
  Index := ChartIndex
  cover := cover
  atlas := c.slice
  hc := c.sliceContinuous
  ho := c.isOpen
  base := base
  hb := hb
  DetLine := DetLine
  unitVector := unitVector
  hd := hd
  hL := hL
  unitDet := unitDet
  unitNormal := unitNormal

local notation "collar" => c.collar base hb unitVector hd hL unitDet unitNormal
local notation "orientedCover" => PinCCollar.orientedCover (collar)

theorem recognize_first (h : c.Symmetric) (f : OrientedCoverWithNormal.Hermitian (orientedCover)) :
    c.HasReflectionLift base hb unitVector unitDet unitNormal f.germ.top ↔ f = (collar).rhoOnCover := by
  refine (c.hasReflectionLift_iff base hb unitVector hd hL unitDet unitNormal h _).trans ?_
  exact ⟨fun he => OrientedCoverWithNormal.Change.ext he, fun he => congrArg
    (fun a : OrientedCoverWithNormal.Hermitian (orientedCover) => a.germ.top) he⟩

theorem recognize_conjugate (h : c.Symmetric) (f : OrientedCoverWithNormal.Hermitian (orientedCover).conjugate) :
    c.HasReflectionLift base hb unitVector unitDet.opposite unitNormal f.germ.top ↔ f = (collar).rhoOnConjugate := by
  refine (c.hasReflectionLift_iff base hb unitVector hd hL unitDet.opposite unitNormal h _).trans ?_
  have he := rhoOnConjugate_top c.slice c.isOpen base hb c.sliceContinuous unitVector hd hL unitDet unitNormal
  refine ⟨fun hf => OrientedCoverWithNormal.Change.ext (hf.trans he.symm), ?_⟩
  rintro rfl
  exact he

theorem recognize_both (h : c.Symmetric) (f : OrientedCoverWithNormal.Hermitian (orientedCover).conjugate.reversed) :
    c.HasReflectionLift base hb unitVector unitDet.opposite unitNormal.opposite f.germ.top ↔ f =
      (collar).rhoOnConjugateDual := by
  refine (c.hasReflectionLift_iff base hb unitVector hd hL unitDet.opposite unitNormal.opposite h _).trans ?_
  have he := rhoOnConjugateDual_top c.slice c.isOpen base hb c.sliceContinuous unitVector hd hL unitDet
    unitNormal
  refine ⟨fun hf => OrientedCoverWithNormal.Change.ext (hf.trans he.symm), ?_⟩
  rintro rfl
  exact he

end Wormholes.PinPlus.PinC.Tube
