module

public import Wormholes.PinCStripBundle

/-!
# Naturality of reflection in the time coordinate

On the central slice, test preservation of the orientation on the real
orientation line and of the normal in the tangent frame. Preservation
of the normal follows from the differential when the normals are given
by the time vector. We do not assume compatibility with a lifted reflection.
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

local notation "z₀" => zeroTime coframes.width
local notation "z₁" => zeroTime coframes'.width
local notation "stripMap" => stripBase h f
local notation "g" => d.atlas.change

variable (base : M → ChartIndex) (hb : ∀ x, x ∈ cover (base x))
  (base' : M' → J') (hb' : ∀ y, y ∈ U' (base' y))

local notation "collarCore" => coframes.core base hb
local notation "sliceCore" => coframes.fixed.sliceCore base hb
local notation "Ψ'" => coframes'.product base' hb'
local notation "onTimeStrip" => d.onStrip base hb base' hb'
local notation "onSlice" => d.onSlice base hb base' hb'

open scoped Manifold

variable {A H A' H' : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup A'] [NormedSpace ℝ A']
  [TopologicalSpace H] [TopologicalSpace H'] {smoothModel : ModelWithCorners ℝ A H}
  {smoothModel' : ModelWithCorners ℝ A' H'} [ChartedSpace H M] [ChartedSpace H' M']
  {DetLine : Type*} [NormedAddCommGroup DetLine] [InnerProductSpace ℝ DetLine]
  (unitVector : DetLine) (he : ‖unitVector‖ = 1) (hL : Module.finrank ℝ DetLine = 1)
  (unitDet : UnitDetSection smoothModel (coframes.fixed.slice.map (frame V)) DetLine)
  (unitNormal : UnitNormal smoothModel (coframes.fixed.slice.map (frame V)))
  (unitDet' : UnitDetSection smoothModel' (coframes'.fixed.slice.map (frame V)) DetLine)
  (unitNormal' : UnitNormal smoothModel' (coframes'.fixed.slice.map (frame V)))

local notation "Y" => oriented coframes.fixed.slice coframes.isOpen base hb coframes.fixed.sliceContinuous
  unitVector unitDet
local notation "Y'" => oriented coframes'.fixed.slice coframes'.isOpen base' hb'
  coframes'.fixed.sliceContinuous unitVector unitDet'
local notation "normalSection" => frameNormal coframes.fixed.slice coframes.isOpen base hb
  coframes.fixed.sliceContinuous unitNormal
local notation "N'" => frameNormal coframes'.fixed.slice coframes'.isOpen base' hb'
  coframes'.fixed.sliceContinuous unitNormal'
local notation "bundleReflection" => bundleRho coframes.fixed.slice coframes.isOpen base hb
  coframes.fixed.sliceContinuous unitVector he hL unitDet unitNormal
local notation "K'" => bundleRho coframes'.fixed.slice coframes'.isOpen base' hb'
  coframes'.fixed.sliceContinuous unitVector he hL unitDet' unitNormal'
local notation "reflectionMap" => coframes.reflect base hb unitVector he hL unitDet unitNormal
local notation "R'" => coframes'.reflect base' hb' unitVector he hL unitDet' unitNormal'


/-- On the real orientation line the transition is det of the change of
orthonormal frame. The character on the complex determinant line is z². -/
def PreservesOrientation : Prop :=
  ∀ i j x, x ∈ cover i → f x ∈ U' j →
    LinearMap.det (frame V (d.atZero.change i j x)).toLinearMap • unitDet.coord i x =
      unitDet'.coord j (f x)

def PreservesNormal : Prop :=
  ∀ i j x, x ∈ cover i → f x ∈ U' j →
    frame V (d.atZero.change i j x) (unitNormal.coord i x) = unitNormal'.coord j (f x)

theorem time_normal
    (hs : ∀ i, ContMDiffOn smoothModel 𝓘(ℝ, V) ∞ (fun x => coframes.coframeAt i (z₀,x) (1,0)) (cover i))
    (hs' : ∀ j, ContMDiffOn smoothModel' 𝓘(ℝ, V) ∞ (fun y => coframes'.coframeAt j (z₁,y) (1,0)) (U' j)) :
    d.PreservesNormal (coframes.sliceNormal coframes.fixed.slice coframes.fixed_slice hs)
      (coframes'.sliceNormal coframes'.fixed.slice coframes'.fixed_slice hs') := by
  intro i j x hx hy
  change frame V (g i j (z₀,x)) (((coframes.metric i).lapse x)⁻¹ • coframes.coframeAt i (z₀,x) (1,0)) =
    ((coframes'.metric j).lapse (f x))⁻¹ • coframes'.coframeAt j (z₁,f x) (1,0)
  rw [map_smul, d.lapse i j x hx hy, d.timeVector i j (z₀,x) hx hy]
  rfl

theorem orientation_opposite (ho : d.PreservesOrientation unitDet unitDet') :
    d.PreservesOrientation unitDet.opposite unitDet'.opposite := by
  intro i j x hx hy
  simp only [UnitDetSection.opposite, smul_neg, ho i j x hx hy]

theorem normal_opposite (hn : d.PreservesNormal unitNormal unitNormal') :
    d.PreservesNormal unitNormal.opposite unitNormal'.opposite := by
  intro i j x hx hy
  simp only [UnitNormal.opposite, map_neg, hn i j x hx hy]

theorem onSlice_oriented (ho : d.PreservesOrientation unitDet unitDet') (p : (sliceCore).TotalSpace) :
    onSlice p ∈ (Y') ↔ p ∈ (Y) := by
  let i := base p.proj
  let j := base' (f p.proj)
  let k := d.atZero.change i j p.proj
  let u := (show pinC V from p.snd)
  change LinearMap.det (frame V (k * u)).toLinearMap • unitVector = unitDet'.coord j (f p.proj) ↔
    LinearMap.det (frame V u).toLinearMap • unitVector = unitDet.coord i p.proj
  rw [map_mul, ← ho i j p.proj (hb _) (hb' _)]
  change LinearMap.det ((frame V k).toLinearMap.comp (frame V u).toLinearMap) • unitVector =
    LinearMap.det (frame V k).toLinearMap • unitDet.coord i p.proj ↔ _
  rw [LinearMap.det_comp, mul_smul]
  rcases orthogonal_det_cases (frame V k) with h₁ | h₁
  · rw [h₁, one_smul, one_smul]
  · rw [h₁, neg_one_smul, neg_one_smul, neg_inj]

theorem onSlice_normal (hn : d.PreservesNormal unitNormal unitNormal') (p : (sliceCore).TotalSpace) :
    N' (onSlice p) = normalSection p := by
  let i := base p.proj
  let j := base' (f p.proj)
  let k := d.atZero.change i j p.proj
  let u := (show pinC V from p.snd)
  change (frame V (k * u)).symm (unitNormal'.coord j (f p.proj)) =
    (frame V u).symm (unitNormal.coord i p.proj)
  apply (LinearIsometryEquiv.symm_apply_eq _).mpr
  rw [map_mul, comp_frame, LinearIsometryEquiv.apply_symm_apply]
  exact (hn i j p.proj (hb _) (hb' _)).symm

theorem onSlice_bundleRho (ho : d.PreservesOrientation unitDet unitDet')
    (hn : d.PreservesNormal unitNormal unitNormal')
    (p : (sliceCore).TotalSpace) : onSlice (bundleReflection p) = K' (onSlice p) :=
  bundleRho_natural coframes.fixed.slice coframes.isOpen base hb coframes.fixed.sliceContinuous unitVector
    he hL unitDet unitNormal
    coframes'.fixed.slice coframes'.isOpen base' hb' coframes'.fixed.sliceContinuous unitVector he hL unitDet'
      unitNormal' (onSlice)
    (d.onSlice_act base hb base' hb') (d.onSlice_oriented base hb base' hb' unitVector unitDet unitDet' ho)
    (d.onSlice_normal base hb base' hb' unitNormal unitNormal' hn) p

theorem onStrip_reflect (ho : d.PreservesOrientation unitDet unitDet')
    (hn : d.PreservesNormal unitNormal unitNormal')
    (p : (collarCore).TotalSpace) : onTimeStrip (reflectionMap p) = R' (onTimeStrip p) := by
  apply (Ψ').injective
  rw [onStrip_product, product_reflect, product_reflect, onStrip_product]
  exact Prod.ext (widen_reverse h _) (d.onSlice_bundleRho base hb base' hb' unitVector he hL unitDet unitNormal
    unitDet' unitNormal' ho hn _)

end Wormholes.PinPlus.PinC.TimeDependentCoframes.StripMap
