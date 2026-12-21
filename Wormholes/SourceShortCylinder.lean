module

public import Wormholes.SourceShortAppend
public import Wormholes.SourceSliceFromCollar

/-!
# The short cylinder C_B(β) with its two boundary identifications

A `SelfBordismRep B` represents a bordism B ⟶ B before passing
to 𝓧-isomorphism classes. The definition records the compact
region and its incoming and outgoing boundaries. It has no
time coordinate or translation hypothesis.

In `TranslationCollar.shortCylinder` take the region [0,β] × B
inside the chosen representative of the germ of spacetime.
Use the original germ of B at both ends, translating it by β
at the outgoing end. This includes the identification of
𝓧-structures, even when these structures have automorphisms.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.Slice

open CategoryTheory Wormholes.Spatial.Germ

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
variable {boundaryModel : Set ModelSpace} {X Y : Slice sources boundaryModel} {s t : ℝ}
open Set LocalTimeTranslations

local notation "germOf" => Functor.obj (germs sources)


/-- A compact region with two disjoint boundary identifications
from B, one incoming and one outgoing, exhausting the boundary. -/
structure SelfBordismRep (X : Slice sources boundaryModel) where
  region : sources.GermRep
  compact : IsCompact region.carrier
  incomingMap : germOf X.germRep ⟶ germOf region
  outgoingMap : germOf X.germRep ⟶ germOf region
  incomingMap_inj : Function.Injective (point incomingMap)
  outgoingMap_inj : Function.Injective (point outgoingMap)
  incoming : OmitsSide incomingMap X.sides.past
  outgoing : OmitsSide outgoingMap X.sides.future
  separate : Disjoint (spatialImage incomingMap) (spatialImage outgoingMap)
  boundary : frontier region.carrier = spatialImage incomingMap ∪ spatialImage outgoingMap

namespace SelfBordismRep

def Appends (a b m : SelfBordismRep X) : Prop :=
  ∃ (l : germOf a.region ⟶ germOf m.region) (r : germOf b.region ⟶ germOf m.region),
    GluedRegions a.outgoingMap b.incomingMap l r ∧ a.incomingMap ≫ l = m.incomingMap ∧ b.outgoingMap ≫ r =
      m.outgoingMap

def Reverses (a : SelfBordismRep X) (conjugation : sources.Conjugation)
    (e : germOf X.germRep ≅ conjugation.germBar.obj (germOf X.germRep)) : Prop :=
  ∃ j : germOf a.region ≅ conjugation.germBar.obj (germOf a.region),
    a.incomingMap ≫ j.hom = e.hom ≫ conjugation.germBar.map a.outgoingMap ∧
    a.outgoingMap ≫ j.hom = e.hom ≫ conjugation.germBar.map a.incomingMap

def Conjugates (a : SelfBordismRep X) (b : SelfBordismRep Y) (conjugation : sources.Conjugation)
    (e : germOf X.germRep ≅ conjugation.germBar.obj (germOf Y.germRep)) : Prop :=
  ∃ j : germOf a.region ≅ conjugation.germBar.obj (germOf b.region),
    a.incomingMap ≫ j.hom = e.hom ≫ conjugation.germBar.map b.incomingMap ∧
    a.outgoingMap ≫ j.hom = e.hom ≫ conjugation.germBar.map b.outgoingMap

end SelfBordismRep

namespace TranslationCollar

variable {d : X.TranslationCollar}

def shortCylinder (h : d.action.Short t) : SelfBordismRep X where
  region := d.action.cylinderRegion t
  compact := by
    let _ := isCompact_iff_compactSpace.mp X.compact
    exact h.cylinderRegion_compact
  incomingMap := d.identifyZeroSlice.hom ≫ start h
  outgoingMap := d.identifyZeroSlice.hom ≫ finish h
  incomingMap_inj := by
    intro x y e
    erw [point_comp,point_comp] at e
    exact (homeomorph d.identifyZeroSlice).injective (start_inj h e)
  outgoingMap_inj := by
    intro x y e
    erw [point_comp d.identifyZeroSlice.hom (finish h) x,point_comp d.identifyZeroSlice.hom (finish h) y] at e
    exact (homeomorph d.identifyZeroSlice).injective (finish_inj h e)
  incoming := (start_omits h).pre d.identifyZeroSlice_past
  outgoing := (finish_omits h).pre d.identifyZeroSlice_future
  separate := by
    erw [spatialImage_pre_iso d.identifyZeroSlice,spatialImage_pre_iso d.identifyZeroSlice]
    exact LocalTimeTranslations.separate h
  boundary := by
    erw [spatialImage_pre_iso d.identifyZeroSlice,spatialImage_pre_iso d.identifyZeroSlice]
    exact LocalTimeTranslations.boundary h

theorem appends (h : d.action.Short s) (k : d.action.Short t)
    (m : d.action.Short (s+t)) : (shortCylinder h).Appends (shortCylinder k) (shortCylinder m) := by
  let _ := isCompact_iff_compactSpace.mp X.compact
  refine ⟨firstPart k, secondPart h m,?_,?_,?_⟩
  · have hj := (adjacent_gluedRegions h k m).of_iso d.identifyZeroSlice.symm (Iso.refl _) (Iso.refl _)
      (p' := (shortCylinder h).outgoingMap) (q' := (shortCylinder k).incomingMap)
      (by change finish h ≫ 𝟙 _ = d.identifyZeroSlice.inv ≫ d.identifyZeroSlice.hom ≫ finish h
          erw [Category.comp_id,Iso.inv_hom_id_assoc])
      (by change start k ≫ 𝟙 _ = d.identifyZeroSlice.inv ≫ d.identifyZeroSlice.hom ≫ start k
          erw [Category.comp_id,Iso.inv_hom_id_assoc])
    simpa only [Iso.refl_inv,Category.id_comp] using! hj
  · change (d.identifyZeroSlice.hom ≫ start h) ≫ firstPart k = d.identifyZeroSlice.hom ≫ start m
    erw [Category.assoc,start_first h k m]
  · change (d.identifyZeroSlice.hom ≫ finish k) ≫ secondPart h m = d.identifyZeroSlice.hom ≫ finish m
    erw [Category.assoc,finish_second h k m]

end TranslationCollar
end Wormholes.Source.SmoothStack.GermRep.Slice
