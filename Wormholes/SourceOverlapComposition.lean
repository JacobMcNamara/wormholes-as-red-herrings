module

public import Wormholes.SourceClosedClasses
public import Wormholes.SourceBoundaryFilling
public import Wormholes.SourceGermRho

/-!
# Reflection positivity and composition of bordisms

The reflection pairing defined on compact regions agrees with
M₁† ∘ M₂ on bordisms by (3.17) and (4.2). Theorem
`isOverlap_iff` also proves the converse for any representative of
the resulting closed 𝓧-manifold.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.Bordism

open CategoryTheory Wormholes.Spatial.Germ

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
variable {S X Y T W Z : sources.GermRep}

open Wormholes.Spatial Outward Outward.ComponentMaps Set
universe z k w
variable {Component : Type z} [Groupoid.{k} Component] {boundaryModel : Set ModelSpace} {sliceFunctor :
  Component ⥤ Slice sources boundaryModel}
  {B D R U V : Boundary.{w} Component}
  {hermitianData : Boundary.HermitianData Component} {forgetArrow : ForgetArrowOfTime hermitianData
    (sliceFunctor ⋙ Slice.forget sources boundaryModel)}

local notation "germOf" => Functor.obj (germs sources)


local notation "emptyBoundary" => Boundary.empty Component

theorem closed_of_rep (o : Reverses (sliceFunctor := sliceFunctor) forgetArrow)
    {x : XBordism sliceFunctor hermitianData (Boundary.empty.{w} Component) (emptyBoundary)}
    {a b : BoundaryMaps sliceFunctor (Boundary.empty.{w} Component) X}
      (h : RepresentsBordism forgetArrow x a b) :
    ∃ n : sources.ClosedXManifold, Nonempty (germOf X ≅ (fullGerm sources).obj (sources.underlying n)) ∧
      sources.classOf n.1 n.2 = identify o x := by
  obtain ⟨n,rfl⟩ := full_representative o x
  obtain ⟨e,_⟩ := h.compare (ofPresentation_boundary o n)
  exact ⟨n,⟨e⟩,(identify_presentation o n).symm⟩

/-- The specified reflection acts on the identification of the 𝓧-structure. -/
abbrev reflectEdges (conjugation : sources.Conjugation) (ρ : Filling.Reflection conjugation sliceFunctor)
    (a : BoundaryMaps sliceFunctor B X) :
    BoundaryMaps sliceFunctor B (conjugation.barGermRep.obj X) :=
  fun i => ρ (B.piece i) ≫ conjugation.germBar.map (a i)

variable (conjugation : sources.Conjugation) (hermitianData : Boundary.HermitianData Component) (sliceFunctor)
  (eb : hermitianData.bar ⋙ sliceFunctor = sliceFunctor ⋙ conjugation.sliceBar boundaryModel)
    (et : hermitianData.reverseArrowOfTime ⋙ sliceFunctor = sliceFunctor ⋙ Slice.reverseArrowOfTime sources
    boundaryModel)
local notation "conjugationComparison" => barComparison sliceFunctor conjugation hermitianData eb
local notation "forgetTimeArrow" => forgetArrowOfTime hermitianData sliceFunctor et
local notation "reversesArrow" => forgetArrowOfTime_reverses hermitianData sliceFunctor et
local notation "conjugationOnRegions" => regionConjugation sliceFunctor conjugation hermitianData eb

local notation "ρ" => rhoGerm conjugation hermitianData eb et

theorem rep_dagger (r : hermitianData.HermitianLaws) {f : XBordism sliceFunctor hermitianData B D}
    {a : BoundaryMaps sliceFunctor B X} {b : BoundaryMaps sliceFunctor D X} (h : RepresentsBordism
      (forgetTimeArrow) f a b) :
    RepresentsBordism (forgetTimeArrow) (dagger hermitianData r (conjugationOnRegions) f)
      (reflectEdges conjugation (ρ) b) (reflectEdges conjugation (ρ) a) := by
  have k := (respectsConjugation sliceFunctor conjugation hermitianData eb).dagger_boundaryMaps
    (bar_reverseArrowOfTime sliceFunctor conjugation hermitianData eb et r) h
  have ha : daggerLeg (forgetTimeArrow) conjugation.germReflection (conjugationComparison) a =
    reflectEdges conjugation (ρ) a :=
    funext fun i => daggerLeg_component conjugation hermitianData eb et a i
  have hb : daggerLeg (forgetTimeArrow) conjugation.germReflection (conjugationComparison) b =
    reflectEdges conjugation (ρ) b :=
    funext fun i => daggerLeg_component conjugation hermitianData eb et b i
  erw [ha,hb] at k
  exact k

variable [LocallyCompactSpace ModelSpace] (r : hermitianData.HermitianLaws)
  {x y : Filling sliceFunctor B} {f g : XBordism sliceFunctor hermitianData (Boundary.empty Component) B}
    (boundaryUnion : BoundaryUnion (boundaryComponents sliceFunctor B))

theorem isOverlap_comp (hx : x.Represents (forgetTimeArrow) f) (hy : y.Represents (forgetTimeArrow) g) :
    x.IsOverlap conjugation (ρ) boundaryUnion y
      (identify (reversesArrow) ((gluingAction (reversesArrow)).compose (dagger hermitianData r
        (conjugationOnRegions) f) g)) := by
  have hd := rep_dagger sliceFunctor conjugation hermitianData eb et r (a := blank sliceFunctor x.region)
    (b := x.boundaryMaps) hx
  have h := boundaryIdentifications_of_represents (reversesArrow) hd
  obtain ⟨T,l,s,k,ht,-⟩ := exists_gluedAlongBoundary y.boundaryIdentifications h
  exact ⟨T,l,s,k.gluedRegions boundaryUnion y.outward.compact h.compact y.outward.embedded,
    closed_of_rep (reversesArrow) (compose_rep (reversesArrow) hy hd k ht)⟩

theorem isOverlap_iff (hx : x.Represents (forgetTimeArrow) f) (hy : y.Represents (forgetTimeArrow) g)
    (closedClass : sources.ClosedIsoClass) :
    x.IsOverlap conjugation (ρ) boundaryUnion y closedClass ↔
      closedClass = identify (reversesArrow) ((gluingAction (reversesArrow)).compose (dagger hermitianData r
        (conjugationOnRegions) f) g) := by
  have h := isOverlap_comp sliceFunctor conjugation hermitianData eb et r boundaryUnion hx hy
  exact ⟨fun k => k.unique h, fun e => e.symm ▸ h⟩

end Wormholes.Source.SmoothStack.GermRep.Bordism
