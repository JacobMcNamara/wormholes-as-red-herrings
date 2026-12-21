module

public import Wormholes.PinCStripCoverMap
public import Wormholes.PinCStripInverseLaws
public import Wormholes.PinCStripLabelLaws
public import Wormholes.PinCStripField

/-!
# Isomorphisms preserving the time coordinate on a Pinᶜ collar

Fix the open interval and use product coordinates on the base. A collar
has a Pinᶜ bundle with coframes and connection, a choice of orientation
and unit normal, and the symmetries in `TimeDependentCoframes.Symmetric`.
A morphism here preserves t, the orientation and the normal. It is a
homeomorphism of total spaces induced by a map in the given charts.
The chart presentation is a witness, so two presentations inducing the
same bundle map give the same morphism.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC

open Filter
open scoped Topology

open CategoryTheory Wormholes.Spatial.Germ
open TimeDependentCoframes

universe r l u v m j a

variable {V : Type r} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V] {DetLine : Type l} [NormedAddCommGroup DetLine]
  [InnerProductSpace ℝ DetLine] {b : ℝ}

structure Collar (V : Type r) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] (DetLine : Type l) [NormedAddCommGroup DetLine]
    [InnerProductSpace ℝ DetLine] (b : ℝ) where
  SpatialChart : Type u
  [normedE : NormedAddCommGroup SpatialChart]
  [spaceE : NormedSpace ℝ SpatialChart]
  VectorSpace : Type a
  [normedA : NormedAddCommGroup VectorSpace]
  [spaceA : NormedSpace ℝ VectorSpace]
  ModelSpace : Type v
  [topologyH : TopologicalSpace ModelSpace]
  model : ModelWithCorners ℝ VectorSpace ModelSpace
  Base : Type m
  [topologyM : TopologicalSpace Base]
  [charted : ChartedSpace ModelSpace Base]
  Index : Type j
  cover : Index → Set Base
  tube : TimeDependentCoframes V SpatialChart cover b
  base : Base → Index
  hb : ∀ x, x ∈ cover (base x)
  unitDet : UnitDetSection model (tube.fixed.slice.map (frame V)) DetLine
  unitNormal : UnitNormal model (tube.fixed.slice.map (frame V))
  symmetry : tube.Symmetric
  timeNormal : tube.TimeNormal unitNormal

namespace Collar

attribute [instance] normedE spaceE normedA spaceA topologyH topologyM charted

variable {X Y Z W : Collar.{r,l,u,v,m,j,a} V DetLine b}

abbrev Total (X : Collar V DetLine b) := (X.tube.core X.base X.hb).TotalSpace
abbrev SliceSpace (X : Collar V DetLine b) :=
  (X.tube.fixed.sliceCore X.base X.hb).TotalSpace

/-- A chart witness for a map on the original bundles. -/
def Represents (X Y : Collar.{r,l,u,v,m,j,a} V DetLine b) (p : X.Total → Y.Total) : Prop :=
  ∃ (f : X.Base → Y.Base) (d : StripMap X.tube Y.tube le_rfl f), IsHomeomorph f ∧
    d.PreservesOrientation X.unitDet Y.unitDet ∧ d.PreservesNormal X.unitNormal Y.unitNormal ∧
    d.onStrip X.base X.hb Y.base Y.hb = p

structure TimePreservingIso (X Y : Collar.{r,l,u,v,m,j,a} V DetLine b) where
  map : X.Total ≃ₜ Y.Total
  valid : Represents X Y map

namespace TimePreservingIso

theorem ext {p q : TimePreservingIso X Y} (h : ∀ x, p.map x = q.map x) : p = q := by
  have he := Homeomorph.ext h
  cases p
  cases q
  congr

def ofStrip {f : X.Base → Y.Base} (d : StripMap X.tube Y.tube le_rfl f)
    (hf : IsHomeomorph f) (ho : d.PreservesOrientation X.unitDet Y.unitDet)
    (hn : d.PreservesNormal X.unitNormal Y.unitNormal) : TimePreservingIso X Y where
  map := {
    toFun := d.onStrip X.base X.hb Y.base Y.hb
    invFun := (d.inverse hf).onStrip Y.base Y.hb X.base X.hb
    left_inv := d.inverse_onStrip_left X.base X.hb Y.base Y.hb hf
    right_inv := d.inverse_onStrip_right X.base X.hb Y.base Y.hb hf
    continuous_toFun := d.continuous_onStrip X.base X.hb Y.base Y.hb
    continuous_invFun := (d.inverse hf).continuous_onStrip Y.base Y.hb X.base X.hb
  }
  valid := ⟨f,d,hf,ho,hn,rfl⟩

def refl (X : Collar V DetLine b) : TimePreservingIso X X where
  map := Homeomorph.refl _
  valid := ⟨id, StripMap.identity X.tube, IsHomeomorph.id,
    StripMap.identity_preservesOrientation X.tube X.unitDet, StripMap.identity_preservesNormal X.tube
      X.unitNormal,
    funext (StripMap.identity_onStrip X.base X.hb)⟩

def trans (p : TimePreservingIso X Y) (q : TimePreservingIso Y Z) : TimePreservingIso X Z where
  map := p.map.trans q.map
  valid := by
    obtain ⟨f,d,hf,ho,hn,hd⟩ := p.valid
    obtain ⟨f',e,hf',ho',hn',he⟩ := q.valid
    refine ⟨f' ∘ f,d.comp e Y.base Y.hb,hf'.comp hf,
      d.comp_preservesOrientation e Y.base Y.hb X.unitDet Y.unitDet Z.unitDet ho ho',
      d.comp_preservesNormal e Y.base Y.hb X.unitNormal Y.unitNormal Z.unitNormal hn hn',?_⟩
    funext x
    rw [StripMap.comp_onStrip, hd, he]
    rfl

def symm (p : TimePreservingIso X Y) : TimePreservingIso Y X where
  map := p.map.symm
  valid := by
    obtain ⟨f,d,hf,ho,hn,hd⟩ := p.valid
    refine ⟨hf.homeomorph.symm,d.inverse hf,hf.homeomorph.symm.isHomeomorph,
      d.inverse_preservesOrientation X.unitDet Y.unitDet hf ho,
      d.inverse_preservesNormal X.unitNormal Y.unitNormal hf hn,?_⟩
    funext y
    apply p.map.injective
    rw [Homeomorph.apply_symm_apply, ← hd]
    exact d.inverse_onStrip_right X.base X.hb Y.base Y.hb hf y

end TimePreservingIso

end Collar

end Wormholes.PinPlus.PinC
