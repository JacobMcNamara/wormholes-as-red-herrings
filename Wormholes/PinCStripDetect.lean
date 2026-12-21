module

public import Wormholes.PinCStripCoverMap
public import Wormholes.PinCStripGermNatural

/-!
# Germ detection on an open strip

The induced isomorphism of oriented covers with normal remembers exactly the germ change of
the original total space. For time-preserving maps of this type,
agreement as germs forces equality everywhere on the common strip.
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
  (e : DetLine)
  (unitDet : UnitDetSection smoothModel (coframes.fixed.slice.map (frame V)) DetLine)
  (unitNormal : UnitNormal smoothModel (coframes.fixed.slice.map (frame V)))
  (unitDet' : UnitDetSection smoothModel' (coframes'.fixed.slice.map (frame V)) DetLine)
  (unitNormal' : UnitNormal smoothModel' (coframes'.fixed.slice.map (frame V)))


open CategoryTheory Wormholes.Spatial.Germ

variable (hf : IsHomeomorph f) (ho : d.PreservesOrientation unitDet unitDet')
  (hn : d.PreservesNormal unitNormal unitNormal')


local notation "m" => d.inducedCoverMap base hb base' hb' e unitDet unitNormal unitDet' unitNormal' hf ho hn
local notation "γ" => d.germ base hb base' hb' hf

theorem germ_eq_iff_onStrip {f₂ : M → M'} (d₂ : StripMap coframes coframes' h f₂)
    (hf₂ : IsHomeomorph f₂) :
    (γ) = d₂.germ base hb base' hb' hf₂ ↔ onTimeStrip = d₂.onStrip base hb base' hb' := by
  constructor
  · intro heq
    have hh (x : (sliceCore).TotalSpace) : onSlice x = d₂.onSlice base hb base' hb' x := by
      have hx : coframes.center base hb x ∈ coframes.zeroSlice base hb := rfl
      have hg := (Arrow.mk_eq.mp heq _ hx).eq_of_nhds
      rw [germMap_apply, germMap_apply, onStrip_center, onStrip_center] at hg
      have ht := congrArg (Ψ') hg
      rw [product_center, product_center] at ht
      exact congrArg Prod.snd ht
    funext p
    apply (Ψ').injective
    rw [onStrip_product, onStrip_product, hh]
  · intro heq
    apply Arrow.mk_eq.mpr
    intro _ _
    apply Eventually.of_forall
    intro p
    rw [germMap_apply, germMap_apply, heq]

theorem inducedCoverMap_eq_iff_germ {f₂ : M → M'} (d₂ : StripMap coframes coframes' h f₂)
    (hf₂ : IsHomeomorph f₂) (ho₂ : d₂.PreservesOrientation unitDet unitDet')
      (hn₂ : d₂.PreservesNormal unitNormal unitNormal') :
    (m) = d₂.inducedCoverMap base hb base' hb' e unitDet unitNormal unitDet' unitNormal' hf₂ ho₂ hn₂ ↔
      (γ) = d₂.germ base hb base' hb' hf₂ :=
  (d.inducedCoverMap_eq_iff_onStrip base hb base' hb' e unitDet unitNormal unitDet' unitNormal' hf ho hn d₂
    hf₂ ho₂ hn₂).trans
    (d.germ_eq_iff_onStrip base hb base' hb' hf d₂ hf₂).symm

end Wormholes.PinPlus.PinC.TimeDependentCoframes.StripMap
