module

public import Wormholes.PinCTimeIsometry
public import Wormholes.PinCNatural
public import Wormholes.PinCTimeUnique

/-!
# The initial condition for the lifted reflection

It is enough to prescribe Clifford multiplication on the oriented
reduction of the zero slice. Equivariance then determines the
remaining values on the slice.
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
local notation "z₀" => zeroTime c.width
local notation "coframeAction" => c.act base hb
local notation "sliceAction" => c.sliceAct base hb
local notation "normalSection" => frameNormal c.slice c.isOpen base hb c.sliceContinuous unitNormal
local notation "O" => oriented c.slice c.isOpen base hb c.sliceContinuous unitVector unitDet

def center (p : (sliceCore).TotalSpace) : (collarCore).TotalSpace := (productCoordinates).symm (z₀,p)

local notation "ι₀" => c.center base hb

theorem center_apply (x : M) (g : pinC V) :
    ι₀ ⟨x,g⟩ = ⟨(z₀,x),g⟩ :=
  (productCoordinates).symm_apply_eq.mpr (c.toProduct_start base hb x g).symm

theorem center_act (p : (sliceCore).TotalSpace) (g : pinC V) :
    ι₀ (sliceAction p g) = coframeAction (ι₀ p) g := by
  apply (productCoordinates).injective
  rw [toProduct_act, center, center, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

theorem reflect_center (p : (sliceCore).TotalSpace) : reflectionMap (ι₀ p) = ι₀ (bundleReflection p) := by
  apply (productCoordinates).injective
  rw [toProduct_reflect, center, center, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  exact Prod.ext (negateTime_zero c.width) rfl

/-- Tests on the original bundle with its connection. The initial
condition uses the normal in an oriented frame, without choosing a
representative of a Pinᶜ transition. -/
structure IsReflection (F : (collarCore).TotalSpace → (collarCore).TotalSpace) : Prop where
  continuous : Continuous F
  proj : ∀ p, (F p).proj = (negateTime b p.proj.1, p.proj.2)
  equivariant : ∀ p g, F (coframeAction p g) = coframeAction (F p) g
  on_frame : ∀ i p, p.proj.2 ∈ cover i →
    frame V (((collarCore).localTriv i (F p)).2) =
      (ℝ ∙ unitNormal.coord i p.proj.2)ᗮ.reflection * frame V (((collarCore).localTriv i p).2)
  parallel : ∀ i (p : ℝ → (collarCore).TotalSpace) (s : ℝ), (p s).proj.2 ∈ cover i →
    ContinuousAt (fun r => (p r).proj.2) s → DifferentiableAt ℝ (basePath i p) s →
    horizontalLift i p s → horizontalLift i (F ∘ p) s
  initial : ∀ p ∈ O, F (ι₀ p) = ι₀ (sliceAction p (incl V (reflectionLift (normalSection p)
    (frameNormal_unit c.slice c.isOpen base hb c.sliceContinuous unitNormal p))))

theorem reflect_isReflection (h : c.Symmetric) :
    c.IsReflection base hb unitVector unitDet unitNormal (reflectionMap) where
  continuous := (reflectionMap).continuous
  proj := c.reflect_proj base hb unitVector hd hL unitDet unitNormal
  equivariant := c.reflect_act base hb unitVector hd hL unitDet unitNormal
  on_frame := c.reflect_frame base hb unitVector hd hL unitDet unitNormal
  parallel i p _ hp hc hd' := (c.reflect_horizontal base hb unitVector hd hL unitDet unitNormal h i p hp hc
    hd').mpr
  initial p hp := by
    rw [reflect_center, bundleRho_on_oriented c.slice c.isOpen base hb c.sliceContinuous unitVector hd hL
      unitDet unitNormal p hp]

include hd hL in
theorem equal_on_center {F : (collarCore).TotalSpace → (collarCore).TotalSpace}
    (h : c.IsReflection base hb unitVector unitDet unitNormal F) (p : (sliceCore).TotalSpace) : F (ι₀ p) =
      reflectionMap (ι₀ p) := by
  obtain ⟨q,hq,k,rfl⟩ := oriented_saturates c.slice c.isOpen base hb c.sliceContinuous unitVector hd hL
    unitDet unitNormal p
  rw [center_act, h.equivariant, reflect_act, h.initial q hq, reflect_center,
    bundleRho_on_oriented c.slice c.isOpen base hb c.sliceContinuous unitVector hd hL unitDet unitNormal q hq]

end Wormholes.PinPlus.PinC.Tube
