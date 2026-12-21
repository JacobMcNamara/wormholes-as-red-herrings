module

public import Wormholes.SourceBoundaryFilling
public import Wormholes.SourceGermRho
public import Wormholes.SourceGermBoundaryMapsIso
public import Wormholes.SourceGermOverlap

/-!
# The overlap of two Euclidean preparations

The dagger changes each boundary identification using (3.17).
Gluing the resulting incoming boundary to the outgoing boundary
of the other preparation gives the unique closed 𝓧-isomorphism
class representing ⟨M₁ | M₂⟩_Bord in (4.2).
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Set

universe u v h v' u'
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel}

local notation "germOf" => Functor.obj (germs sources)

namespace Bordism

open Wormholes.Spatial Germ Outward Outward.ComponentMaps
universe z k w
variable {Component : Type z} [Groupoid.{k} Component] {boundaryModel : Set ModelSpace} {sliceFunctor :
  Component ⥤ Slice sources boundaryModel}
  {B : Boundary.{w} Component}
local notation "componentGerm" => sliceFunctor ⋙ Slice.forget sources boundaryModel

namespace Filling

variable (conjugation : sources.Conjugation) (hermitianData : Boundary.HermitianData Component) (sliceFunctor)
  (eb : hermitianData.bar ⋙ sliceFunctor = sliceFunctor ⋙ conjugation.sliceBar boundaryModel)
    (et : hermitianData.reverseArrowOfTime ⋙ sliceFunctor = sliceFunctor ⋙ Slice.reverseArrowOfTime sources
    boundaryModel)
  (r : hermitianData.HermitianLaws)

local notation "conjugationComparison" => barComparison sliceFunctor conjugation hermitianData eb
local notation "forgetTimeArrow" => forgetArrowOfTime hermitianData sliceFunctor et
local notation "rev" => forgetArrowOfTime_reverses hermitianData sliceFunctor et
local notation "conjugationOnRegions" => regionConjugation sliceFunctor conjugation hermitianData eb
local notation "ρ" => rhoGerm conjugation hermitianData eb et

variable {x y : Filling sliceFunctor B}
  {f g : BordismIsoClass (outgoingRegions sliceFunctor).restriction hermitianData (Boundary.empty.{w}
    Component) B}

theorem dagger_boundary (hx : x.Represents (forgetTimeArrow) f) :
    (outgoingRegions sliceFunctor).realization.Represents (forgetTimeArrow) (dagger hermitianData r
      (conjugationOnRegions) f)
      (x.reflected conjugation (ρ)) (nil (componentGerm) (germOf (conjugation.barGermRep.obj x.region))) := by
  have hd := (respectsConjugation sliceFunctor conjugation hermitianData eb).dagger_boundaryMaps
    (bar_reverseArrowOfTime sliceFunctor conjugation hermitianData eb et r) hx
  have e : daggerLeg (forgetTimeArrow) conjugation.germReflection (conjugationComparison) x.boundaryMaps =
    x.reflected conjugation (ρ) :=
    funext fun i => daggerLeg_component conjugation hermitianData eb et x.boundaryMaps i
  have h : daggerLeg (forgetTimeArrow) conjugation.germReflection (conjugationComparison) (nil (componentGerm)
    (germOf x.region)) =
      nil (componentGerm) (germOf (conjugation.barGermRep.obj x.region)) := funext fun i => PEmpty.elim i
  erw [e,h] at hd
  exact hd

variable [LocallyCompactSpace ModelSpace] (boundaryUnion : BoundaryUnion (boundaryComponents sliceFunctor B))

theorem isOverlap (hx : x.Represents (forgetTimeArrow) f) (hy : y.Represents (forgetTimeArrow) g) :
    x.IsOverlap conjugation (ρ) boundaryUnion y ((identify (rev))
      (Realization.ClosedUnderGluing.compose (closed_under_gluing (rev)) (dagger hermitianData r
        (conjugationOnRegions) f) g)) := by
  have hd := dagger_boundary sliceFunctor conjugation hermitianData eb et r hx
  have k := boundaryIdentifications_of_represents (rev) (X := conjugation.barGermRep.obj x.region)
    (a := x.reflected conjugation (ρ)) (b := nil (componentGerm) (germOf (conjugation.barGermRep.obj
      x.region))) hd
  obtain ⟨T,i,j,m,_⟩ := y.boundaryIdentifications.exists_gluing boundaryUnion k
  refine ⟨T,i,j,m,?_⟩
  have hc := (Realization.ClosedUnderGluing.isComposite (closed_under_gluing (rev))
    (dagger hermitianData r (conjugationOnRegions) f) g).on_cone hy hd
      (boundaryPushout boundaryUnion (b := y.boundaryMaps) (c := x.reflected conjugation (ρ)) m.gluingSquare)
  rw [post_nil,post_nil] at hc
  exact identifies (rev) hc

include r in
theorem existsUnique_overlap (x y : Filling sliceFunctor B) : ∃! c, x.IsOverlap conjugation
    (ρ) boundaryUnion y c := by
  obtain ⟨f,hf⟩ := x.represents (rev)
  obtain ⟨g,hg⟩ := y.represents (rev)
  have h := isOverlap sliceFunctor conjugation hermitianData eb et r boundaryUnion hf hg
  exact ⟨_,h,fun _ he => he.unique h⟩

end Filling
end Bordism
end Wormholes.Source.SmoothStack.GermRep
