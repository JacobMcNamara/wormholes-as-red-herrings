module

public import Wormholes.GermCoverReversal

/-!
# A frame cover and an auxiliary covering space over the same spacetime

The two maps of covering spaces in a change of coordinates lie
over the same germ of a map of spacetime. The deck transformation
of the frame cover leaves the auxiliary covering space fixed.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ

open CategoryTheory

universe u v b g

structure FrameAndGaugeCovers (V : Type*) where
  frame : OrientedCoverWithNormal.{u,v} V
  space : Slice.{b}
  gauge : Slice.{g}
  frameProj : Projection frame.cover.base.slice space.slice
  gaugeProj : Projection gauge.slice space.slice

namespace FrameAndGaugeCovers

variable {V : Type*} {X Y Z : FrameAndGaugeCovers.{u,v,b,g} V}

structure Change (X Y : FrameAndGaugeCovers.{u,v,b,g} V) where
  frame : X.frame ⟶ Y.frame
  space : Arrow X.space.slice Y.space.slice
  gauge : Arrow X.gauge.slice Y.gauge.slice
  frameLift : frame.germ.down.Lifts X.frameProj Y.frameProj space
  gaugeLift : gauge.Lifts X.gaugeProj Y.gaugeProj space

namespace Change

theorem ext {f h : Change X Y} (hm : f.frame = h.frame) (hs : f.space = h.space)
    (hg : f.gauge = h.gauge) : f = h := by
  cases f
  cases h
  congr

def refl (X : FrameAndGaugeCovers.{u,v,b,g} V) : Change X X where
  frame := 𝟙 X.frame
  space := Arrow.refl _
  gauge := Arrow.refl _
  frameLift := Arrow.lifts_refl _
  gaugeLift := Arrow.lifts_refl _

def trans (f : Change X Y) (h : Change Y Z) : Change X Z where
  frame := f.frame ≫ h.frame
  space := f.space.trans h.space
  gauge := f.gauge.trans h.gauge
  frameLift := f.frameLift.trans h.frameLift
  gaugeLift := f.gaugeLift.trans h.gaugeLift

def symm (f : Change X Y) : Change Y X where
  frame := Groupoid.inv f.frame
  space := f.space.symm
  gauge := f.gauge.symm
  frameLift := f.frameLift.symm
  gaugeLift := f.gaugeLift.symm

end Change

instance frameGaugeGroupoid : Groupoid (FrameAndGaugeCovers.{u,v,b,g} V) where
  Hom := Change
  id := Change.refl
  comp := Change.trans
  inv := Change.symm
  id_comp f := Change.ext (Category.id_comp f.frame)
    (Arrow.refl_trans f.space) (Arrow.refl_trans f.gauge)
  comp_id f := Change.ext (Category.comp_id f.frame)
    (Arrow.trans_refl f.space) (Arrow.trans_refl f.gauge)
  assoc f h k := Change.ext (Category.assoc f.frame h.frame k.frame)
    (Arrow.assoc f.space h.space k.space) (Arrow.assoc f.gauge h.gauge k.gauge)
  comp_inv f := Change.ext (Groupoid.comp_inv f.frame)
    (Arrow.self_trans_symm f.space) (Arrow.self_trans_symm f.gauge)
  inv_comp f := Change.ext (Groupoid.inv_comp f.frame)
    (Arrow.symm_trans_self f.space) (Arrow.symm_trans_self f.gauge)

def toFrameCover (V : Type*) : FrameAndGaugeCovers.{u,v,b,g} V ⥤ OrientedCoverWithNormal.{u,v} V where
  obj := frame
  map f := f.frame
  map_id _ := rfl
  map_comp _ _ := rfl

def toSpace (V : Type*) : FrameAndGaugeCovers.{u,v,b,g} V ⥤ Slice.{b} where
  obj := space
  map f := f.space
  map_id _ := rfl
  map_comp _ _ := rfl

def toGauge (V : Type*) : FrameAndGaugeCovers.{u,v,b,g} V ⥤ Slice.{g} where
  obj := gauge
  map f := f.gauge
  map_id _ := rfl
  map_comp _ _ := rfl

def interchange (X : FrameAndGaugeCovers.{u,v,b,g} V) : X ⟶ X :=
  ⟨X.frame.interchange, Arrow.refl _, Arrow.refl _, Arrow.lifts_refl _, Arrow.lifts_refl _⟩

theorem interchange_square (X : FrameAndGaugeCovers.{u,v,b,g} V) :
    X.interchange ≫ X.interchange = 𝟙 X :=
  Change.ext X.frame.interchange_square (Arrow.refl_trans (Arrow.refl X.space.slice))
    (Arrow.refl_trans (Arrow.refl X.gauge.slice))

theorem interchange_natural (f : X ⟶ Y) :
    f ≫ Y.interchange = X.interchange ≫ f :=
  Change.ext ((OrientedCoverWithNormal.deckIso V).hom.naturality f.frame)
    ((Arrow.trans_refl f.space).trans (Arrow.refl_trans f.space).symm)
    ((Arrow.trans_refl f.gauge).trans (Arrow.refl_trans f.gauge).symm)

def deckIso (V : Type*) : 𝟭 (FrameAndGaugeCovers.{u,v,b,g} V) ≅ 𝟭 (FrameAndGaugeCovers.{u,v,b,g} V) :=
  NatIso.ofComponents (fun X =>
    ⟨X.interchange, X.interchange, X.interchange_square, X.interchange_square⟩)
    (fun f => interchange_natural f)

end FrameAndGaugeCovers

end Wormholes.Spatial.Germ
