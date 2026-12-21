module

public import Wormholes.SourceGermCatalogue
public import Wormholes.SourceGermConjugateBoundaryMaps
public import Wormholes.SourceGermConjugateTwice

/-!
# Conjugation of a region with its outgoing boundary identification
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Opposite TopologicalSpace Wormholes.Spatial.Germ

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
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

theorem OutgoingRegion.ext {x y : OutgoingRegion.{u,v,h,v',u',z,k,w} sliceFunctor} (ht : x.region = y.region)
    (hb : x.boundary = y.boundary)
    (he : post (componentGerm) (A := x.boundary) x.boundaryMaps (eqToHom (congrArg (germs sources).obj ht)) =
      ComponentMaps.pull (componentGerm) (eqToHom hb) y.boundaryMaps) : x = y := by
  obtain ⟨X,B,a,h⟩ := x
  obtain ⟨Y,D,c,k⟩ := y
  change X = Y at ht
  change B = D at hb
  subst Y D
  change post (componentGerm) (A := B) a (𝟙 (germOf X)) = ComponentMaps.pull (componentGerm) (𝟙 B) c at he
  erw [post_id,pull_id] at he
  subst c
  rfl

variable {conjugation : sources.Conjugation} {b : Component ⥤ Component}
  {δ : b ⋙ (sliceFunctor ⋙ Slice.forget sources boundaryModel) ≅ (sliceFunctor ⋙ Slice.forget sources
    boundaryModel) ⋙ conjugation.germReflection.functor}
  (hd : PreservesFuture (sliceFunctor := sliceFunctor) conjugation b δ)

def barEntry (x : OutgoingRegion.{u,v,h,v',u',z,k,w} sliceFunctor) : OutgoingRegion.{u,v,h,v',u',z,k,w}
    sliceFunctor where
  region := conjugation.barGermRep.obj x.region
  boundary := (Boundary.map b).obj x.boundary
  boundaryMaps := ComponentMaps.conjugate conjugation.germReflection b (componentGerm) δ (A := x.boundary)
    (M := germOf x.region) x.boundaryMaps
  boundaryIdentifications := x.boundaryIdentifications.conjugate hd

theorem barEntry_twice (hb : b ⋙ b = 𝟭 Component)
    (h : DoubleBar conjugation.germReflection b (componentGerm) δ conjugation.germBar_square hb)
    (x : OutgoingRegion.{u,v,h,v',u',z,k,w} sliceFunctor) : barEntry hd (barEntry hd x) = x := by
  refine OutgoingRegion.ext (conjugation.barGermRep_obj_square x.region)
    (Functor.congr_obj (Boundary.map_involutive b hb) x.boundary) ?_
  exact conjugate_twice conjugation.germReflection b (componentGerm) δ conjugation.germBar_square hb h
    (B := x.boundary) (M := germOf x.region) x.boundaryMaps

end Bordism

end Wormholes.Source.SmoothStack.GermRep
