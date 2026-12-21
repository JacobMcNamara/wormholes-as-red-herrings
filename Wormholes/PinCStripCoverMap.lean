module

public import Wormholes.PinCStripCover
public import Wormholes.PinCStripNatural

/-!
# The isomorphism of covers induced by a change of charts

A change preserving the fields over a spatial homeomorphism
determines isomorphisms of the principal and projected bundles
as germs along the slice at time zero. Naturality of ρ uses
the inverse dual of the conjugate isomorphism.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.TimeDependentCoframes.StripMap

open Filter
open scoped Topology

open Wormholes.Spatial.Germ.Cylinder
open Set
open scoped ContDiff

universe u

variable {M M' : Type u} {V VectorSpace ChartIndex E' J' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Nontrivial V] [FiniteDimensional ℝ V] [TopologicalSpace M] [TopologicalSpace M']
  [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {b b' : ℝ} {cover : ChartIndex → Set M} {U' : J' → Set M'}
  {coframes : TimeDependentCoframes V VectorSpace cover b} {coframes' : TimeDependentCoframes V E' U' b'}
    {h : b ≤ b'} {f : M → M'}
  (d : StripMap coframes coframes' h f)


variable (base : M → ChartIndex) (hb : ∀ x, x ∈ cover (base x))
  (base' : M' → J') (hb' : ∀ y, y ∈ U' (base' y))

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

local notation "bundleReflection" => bundleRho coframes.fixed.slice coframes.isOpen base hb
  coframes.fixed.sliceContinuous unitVector he hL unitDet unitNormal
local notation "K'" => bundleRho coframes'.fixed.slice coframes'.isOpen base' hb'
  coframes'.fixed.sliceContinuous unitVector he hL unitDet' unitNormal'

open CategoryTheory Wormholes.Spatial.Germ

variable (hf : IsHomeomorph f) (ho : d.PreservesOrientation unitDet unitDet')
  (hn : d.PreservesNormal unitNormal unitNormal')

local notation "X" => orientedCover coframes.fixed.slice coframes.isOpen base hb coframes.fixed.sliceContinuous
  unitVector unitDet unitNormal
local notation "X'" => orientedCover coframes'.fixed.slice coframes'.isOpen base' hb'
  coframes'.fixed.sliceContinuous unitVector unitDet' unitNormal'
local notation "ρ" => rhoOnCover coframes.fixed.slice coframes.isOpen base hb coframes.fixed.sliceContinuous
  unitVector he hL unitDet unitNormal
local notation "ρ'" => rhoOnCover coframes'.fixed.slice coframes'.isOpen base' hb'
  coframes'.fixed.sliceContinuous unitVector he hL unitDet' unitNormal'


def inducedCoverMap (hf : IsHomeomorph f) (ho : d.PreservesOrientation unitDet unitDet')
    (hn : d.PreservesNormal unitNormal unitNormal') :
    (X) ⟶ (X') where
  germ := d.coverChange base hb base' hb' hf
  orientation x := d.onSlice_oriented base hb base' hb' unitVector unitDet unitDet' ho x.val.2
  normal x := d.onSlice_normal base hb base' hb' unitNormal unitNormal' hn x.val.2

local notation "m" => d.inducedCoverMap base hb base' hb' unitVector unitDet unitNormal unitDet' unitNormal'
  hf ho hn

theorem inducedCoverMap_top :
    (m).germ.top = Cylinder.vertical (d.sliceEquiv base hb base' hb' hf) := rfl

theorem inducedCoverMap_germ :
    (d.germ base hb base' hb' hf).trans (coframes'.germ base' hb') =
      (coframes.germ base hb).trans (m).germ.top :=
  d.germ_vertical base hb base' hb' hf

theorem inducedCoverMap_natural :
    m ≫ ρ' = ρ ≫ (OrientedCoverWithNormal.reverseArrowOfTime V).map ((OrientedCoverWithNormal.bar V).map
      (m)) := by
  apply OrientedCoverWithNormal.Change.ext
  change (Cylinder.vertical (d.sliceEquiv base hb base' hb' hf)).trans (Cylinder.reflected (K')) =
    (Cylinder.reflected (bundleReflection)).trans (Cylinder.vertical (d.sliceEquiv base hb base' hb' hf))
  apply Arrow.mk_eq.mpr
  intro _ _
  exact Eventually.of_forall fun p => Prod.ext rfl
    (d.onSlice_bundleRho base hb base' hb' unitVector he hL unitDet unitNormal unitDet' unitNormal' ho hn
      p.2).symm

theorem inducedCoverMap_eq_iff_onSlice {f₂ : M → M'} (d₂ : StripMap coframes coframes' h f₂)
    (hf₂ : IsHomeomorph f₂) (ho₂ : d₂.PreservesOrientation unitDet unitDet')
      (hn₂ : d₂.PreservesNormal unitNormal unitNormal') :
    (m) = d₂.inducedCoverMap base hb base' hb' unitVector unitDet unitNormal unitDet' unitNormal' hf₂ ho₂ hn₂ ↔
      onSlice = d₂.onSlice base hb base' hb' := by
  constructor
  · intro heq
    funext p
    have hw := congrArg (fun k : (X) ⟶ (X') =>
      k.germ.top.onSlice (Cylinder.zeroHomeomorph _ p)) heq
    exact (Cylinder.zeroHomeomorph _).injective hw
  · intro heq
    apply OrientedCoverWithNormal.Change.ext
    exact congrArg Cylinder.vertical (Homeomorph.ext (congrFun heq))

theorem inducedCoverMap_eq_iff_onStrip {f₂ : M → M'} (d₂ : StripMap coframes coframes' h f₂)
    (hf₂ : IsHomeomorph f₂) (ho₂ : d₂.PreservesOrientation unitDet unitDet')
      (hn₂ : d₂.PreservesNormal unitNormal unitNormal') :
    (m) = d₂.inducedCoverMap base hb base' hb' unitVector unitDet unitNormal unitDet' unitNormal' hf₂ ho₂ hn₂ ↔
      onTimeStrip = d₂.onStrip base hb base' hb' := by
  rw [inducedCoverMap_eq_iff_onSlice]
  constructor
  · intro heq
    funext p
    apply (Ψ').injective
    rw [onStrip_product, onStrip_product, heq]
  · intro heq
    funext p
    have hk := congrFun heq (coframes.center base hb p)
    rw [onStrip_center, onStrip_center] at hk
    have ht := congrArg (Ψ') hk
    rw [product_center, product_center] at ht
    exact congrArg Prod.snd ht

end Wormholes.PinPlus.PinC.TimeDependentCoframes.StripMap
