module

public import Wormholes.SourceSplicedBar
public import Wormholes.SourceBoundaryTwists
public import Wormholes.SourceTrace
public import Wormholes.UnitaryBordism

/-!
# Unitary bordisms of 𝓧-manifolds (§§3.1–3.2)

The functor L sends a spatial manifold B to its germ of spacetime
with its arrow of time. It can forget the choice of ρ_B. Morphisms
in the domain can therefore be restricted to unitary isomorphisms.

Conjugation, reversal of the arrow of time, the Hermitian structures
and extension of the boundary twists across every bordism supply
the unitary structure on the category constructed here.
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


variable (conjugation : sources.Conjugation) (hermitianData : Boundary.HermitianData Component) (sliceFunctor)
  (eb : hermitianData.bar ⋙ sliceFunctor = sliceFunctor ⋙ conjugation.sliceBar boundaryModel)
    (et : hermitianData.reverseArrowOfTime ⋙ sliceFunctor = sliceFunctor ⋙ Slice.reverseArrowOfTime sources
    boundaryModel)
local notation "conjugationComparison" => barComparison sliceFunctor conjugation hermitianData eb
local notation "forgetTimeArrow" => forgetArrowOfTime hermitianData sliceFunctor et
local notation "reversesArrow" => forgetArrowOfTime_reverses hermitianData sliceFunctor et
local notation "conjugationOnRegions" => regionConjugation sliceFunctor conjugation hermitianData eb
local notation "Γ" => conjugateEdges conjugation hermitianData.bar (conjugationComparison)

theorem rep_bar (r : hermitianData.HermitianLaws) {f : XBordism sliceFunctor hermitianData B D}
    {a : BoundaryMaps sliceFunctor B X} {b : BoundaryMaps sliceFunctor D X}
    (hf : RepresentsBordism (forgetTimeArrow) f a b) : RepresentsBordism (forgetTimeArrow)
      (Outward.bar hermitianData r (conjugationOnRegions) f) (Γ a) (Γ b) :=
  (respectsConjugation sliceFunctor conjugation hermitianData eb).bar (bar_reverseArrowOfTime sliceFunctor conjugation
    hermitianData eb et r) hf

variable [LocallyCompactSpace ModelSpace]

theorem bar_compose (r : hermitianData.HermitianLaws) (g : XBordism sliceFunctor hermitianData D R)
    (f : XBordism sliceFunctor hermitianData B D) :
    Outward.bar hermitianData r (conjugationOnRegions) ((gluingAction (reversesArrow)).compose g f) =
      (gluingAction (reversesArrow)).compose (Outward.bar hermitianData r (conjugationOnRegions) g)
        (Outward.bar hermitianData r (conjugationOnRegions) f) := by
  obtain ⟨X,a,b,hf,h⟩ := exists_boundaryIdentifications (reversesArrow) f
  obtain ⟨Y,c,d,hg,k⟩ := exists_boundaryIdentifications (reversesArrow) g
  obtain ⟨T,l,s,hs,ht,-⟩ := exists_gluedAlongBoundary h k
  symm
  apply compose_eq (reversesArrow) (rep_bar sliceFunctor conjugation hermitianData eb et r (a := a) (b := b) hf)
    (rep_bar sliceFunctor conjugation hermitianData eb et r (a := c) (b := d) hg)
      (hs.bar conjugation hermitianData.bar (conjugationComparison))
  rw [conjugate_along,conjugate_along]
  exact rep_bar sliceFunctor conjugation hermitianData eb et r (compose_rep (reversesArrow) hf hg hs ht)

/-- All wiring and composition laws are consequences of geometry. -/
def unitary (comm : hermitianData.bar ⋙ hermitianData.reverseArrowOfTime = hermitianData.reverseArrowOfTime
    ⋙ hermitianData.bar)
    (herm : hermitianData.ConjugatesRho comm) (boundaryTwistsExtend : BoundaryTwistsExtend.{u,v,h,v',u',z,k,w}
      sliceFunctor hermitianData) :
    UnitaryBordism (outgoingRegions.{u,v,h,v',u',z,k,w} sliceFunctor).restriction hermitianData where
  commute := comm
  hermitian := herm
  union := Bordism.union sliceFunctor
  gluing := gluingAction (reversesArrow)
  regionConjugation := conjugationOnRegions
  monoidal := (respectsConjugation sliceFunctor conjugation hermitianData eb).conjugationDisjointUnion
    (unions sliceFunctor)
  twist_invariant := (twistsExtend_iff_invariant sliceFunctor hermitianData).mp boundaryTwistsExtend
  covariant := fun g f => bar_compose sliceFunctor conjugation hermitianData eb et _ g f

end Wormholes.Source.SmoothStack.GermRep.Bordism
