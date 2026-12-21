module

public import Wormholes.SourceTimeTranslationsCutPushout
public import Wormholes.SourceCylinderModelCylinder
public import Wormholes.SourceGermCutEntry

/-!
# Cutting off a sufficiently short outgoing cylinder
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Opposite TopologicalSpace Wormholes.Spatial.Germ

universe u v h v' u'
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel}
variable {X Y Z T : sources.GermRep}
variable {S : sources.GermRep}

namespace Bordism
open Wormholes.Spatial Outward Outward.ComponentMaps Set
universe z k w
variable {Component : Type z} [Groupoid.{k} Component] {boundaryModel : Set ModelSpace} {sliceFunctor :
  Component ⥤ Slice sources boundaryModel}
  {B D R : Boundary.{w} Component}
local notation "componentGerm" => sliceFunctor ⋙ Slice.forget sources boundaryModel

universe b
variable {SpatialFactor : Type b} [TopologicalSpace SpatialFactor]

namespace CylinderModel
variable (cylinderModel : CylinderModel sliceFunctor B SpatialFactor) {s t : ℝ}

variable [CompactSpace SpatialFactor] {a : BoundaryMaps sliceFunctor D X} {d : BoundaryMaps sliceFunctor B X}

theorem cuts (h : BoundaryIdentifications a d) :
    ∃ r : ℝ, 0 < r ∧ ∀ t, 0 < t → t < r →
      ∃ c : cylinderModel.translations.Cut X (boundaryImage a) t, c.chart.germ =
        cylinderModel.zeroSliceMap d := by
  apply cylinderModel.translations.cuts (cylinderModel.zeroSliceMap d)
    (cylinderModel.zeroSliceMap_injective h.outgoingEmbedded) (cylinderModel.zeroSliceMap_omits h.outgoing)
  · let f := family (boundaryComponents sliceFunctor D)
    have he : spatialImage (f.desc a) = boundaryImage a := f.image_desc a
    rw [← he]
    exact spatialImage_compact f.apex.compact _
  · rw [cylinderModel.image_zeroSliceMap]
    exact h.separate
  · exact h.compact
  · rw [cylinderModel.image_zeroSliceMap]
    exact h.boundary

theorem cut_boundary (h : BoundaryIdentifications a d) (c : cylinderModel.translations.Cut X (boundaryImage
    a) t) :
    ∃ b : BoundaryMaps sliceFunctor D c.core, BoundaryIdentifications b (cylinderModel.boundaryMaps
      c.cutBoundary) ∧ post (componentGerm) (A := D) b c.left = a := by
  obtain ⟨b,hb,hp,he,hl⟩ := cut_incomingBoundary h.incomingEmbedded h.incoming c.core_sub c.cover.le
    c.compact_band c.away
  refine ⟨b,⟨c.compact,hb,cylinderModel.boundaryMaps_injective c.cutBoundary_injective,hp,
    cylinderModel.boundaryMaps_outgoing c.omits,?_,?_⟩,funext hl⟩
  · erw [he,cylinderModel.boundaryImage_boundaryMaps]
    exact c.away_cutBoundary
  · erw [he,cylinderModel.boundaryImage_boundaryMaps,c.image_cutBoundary]
    exact c.boundary

variable {hermitianData : Boundary.HermitianData Component} {forgetArrow : ForgetArrowOfTime hermitianData
  (sliceFunctor ⋙ Slice.forget sources boundaryModel)}
  (o : Reverses (sliceFunctor := sliceFunctor) forgetArrow) [LocallyCompactSpace ModelSpace]

theorem cut (f : BordismIsoClass (outgoingRegions sliceFunctor).restriction hermitianData D B) :
    ∃ r : ℝ, 0 < r ∧ ∀ t (ht : 0 < t), t < r →
      ∃ g : BordismIsoClass (outgoingRegions sliceFunctor).restriction hermitianData D B,
        Realization.ClosedUnderGluing.compose (closed_under_gluing o) (cylinderModel.cylinder o ht) g = f := by
  obtain ⟨X,a,d,hf,h⟩ := exists_boundaryIdentifications o f
  obtain ⟨r,hr,hh⟩ := cylinderModel.cuts h
  refine ⟨r,hr,fun t ht htr => ?_⟩
  obtain ⟨c,hc⟩ := hh t ht htr
  obtain ⟨b,hb,hb'⟩ := cylinderModel.cut_boundary h c
  obtain ⟨g,hg⟩ := exists_bordism o hb
  refine ⟨g,cylinderModel.compose_eq o c.pushout hg (cylinderModel.cylinder_boundary o ht) ?_⟩
  erw [hb',cylinderModel.boundaryMaps_post,c.finish_right,hc,cylinderModel.boundaryMaps_zeroSliceMap]
  exact hf

theorem factor (f : BordismIsoClass (outgoingRegions sliceFunctor).restriction hermitianData D B) :
    ∃ (t : ℝ) (ht : 0 < t), ∃ g : BordismIsoClass (outgoingRegions sliceFunctor).restriction hermitianData D B,
      Realization.ClosedUnderGluing.compose (closed_under_gluing o) (cylinderModel.cylinder o ht) g = f := by
  obtain ⟨r,hr,h⟩ := cylinderModel.cut o f
  obtain ⟨t,ht,ht'⟩ := exists_between hr
  exact ⟨t,ht,h t ht ht'⟩

end CylinderModel

end Bordism

end Wormholes.Source.SmoothStack.GermRep
