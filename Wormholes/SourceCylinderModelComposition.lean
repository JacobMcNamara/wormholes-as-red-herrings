module

public import Wormholes.SourceCylinderModel
public import Wormholes.SourceGermOperations

/-!
# Composition of cylinder bordisms along a common spatial slice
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
local notation "germOf" => Functor.obj (germs sources)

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

theorem boundaryMaps_post (g : germOf cylinderModel.translations.zeroSlice ⟶ germOf X) (l : germOf X ⟶
    germOf T) :
    post (componentGerm) (A := B) (cylinderModel.boundaryMaps g) l = cylinderModel.boundaryMaps (g ≫ l) := by
  funext i
  change (cylinderModel.boundaryUnion.leg i ≫ cylinderModel.zeroSliceIdentification.hom ≫ g) ≫ l = _
  rw [Category.assoc,Category.assoc]
  rfl

theorem boundaryMaps_pushout {g : germOf cylinderModel.translations.zeroSlice ⟶ germOf X}
    {f : germOf cylinderModel.translations.zeroSlice ⟶ germOf Y}
    {l : germOf X ⟶ germOf T} {r : germOf Y ⟶ germOf T} (h : IsPushout g f l r) :
    IsPushout (cylinderModel.boundaryUnion.desc (cylinderModel.boundaryMaps g))
      (cylinderModel.boundaryUnion.desc (cylinderModel.boundaryMaps f)) l r := by
  rw [cylinderModel.desc_boundaryMaps,cylinderModel.desc_boundaryMaps]
  exact h.of_iso' cylinderModel.zeroSliceIdentification (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp) (by simp) (by simp) (by simp)

variable {hermitianData : Boundary.HermitianData Component} {forgetArrow : ForgetArrowOfTime hermitianData
  (sliceFunctor ⋙ Slice.forget sources boundaryModel)}
  [LocallyCompactSpace ModelSpace] (o : Reverses (sliceFunctor := sliceFunctor) forgetArrow)

theorem compose_eq {a : BoundaryMaps sliceFunctor D X} {d : BoundaryMaps sliceFunctor R Y}
    {g : germOf cylinderModel.translations.zeroSlice ⟶ germOf X}
      {f : germOf cylinderModel.translations.zeroSlice ⟶ germOf Y}
    {l : germOf X ⟶ germOf T} {r : germOf Y ⟶ germOf T} (h : IsPushout g f l r)
    {x : BordismIsoClass (outgoingRegions sliceFunctor).restriction hermitianData D B}
    {y : BordismIsoClass (outgoingRegions sliceFunctor).restriction hermitianData B R}
    {z : BordismIsoClass (outgoingRegions sliceFunctor).restriction hermitianData D R}
    (hx : (outgoingRegions sliceFunctor).realization.Represents forgetArrow x (M :=
      germOf X) a (cylinderModel.boundaryMaps g))
    (hy : (outgoingRegions sliceFunctor).realization.Represents forgetArrow y (M := germOf Y)
      (cylinderModel.boundaryMaps f) d)
    (hz : (outgoingRegions sliceFunctor).realization.Represents forgetArrow z (post (componentGerm) (A := D) a l)
      (post (componentGerm) (A := R) d r)) :
    Realization.ClosedUnderGluing.compose (closed_under_gluing o) y x = z := by
  exact (Realization.ClosedUnderGluing.isComposite (closed_under_gluing o) y x).unique
    ⟨germOf X,germOf Y,a,cylinderModel.boundaryMaps g,cylinderModel.boundaryMaps f,d,boundaryPushout
      cylinderModel.boundaryUnion (b := cylinderModel.boundaryMaps g) (c := cylinderModel.boundaryMaps f)
      (cylinderModel.boundaryMaps_pushout h),hx,hy,hz⟩

end CylinderModel

end Bordism

end Wormholes.Source.SmoothStack.GermRep
