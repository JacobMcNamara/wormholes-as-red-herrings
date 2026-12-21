module

public import Wormholes.SourceGermForgetArrowOfTime
public import Wormholes.SourceGermSliceBar
public import Wormholes.SourceGermConjugateRegion

/-!
# Conjugation and reversal of the arrow of time on germs of spacetime

Assume the functor to spatial manifolds respects conjugation and
reversal of the arrow of time. The comparisons below are then
induced by these equalities of functors. The last equation uses
the laws of the Hermitian structure.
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

namespace Bordism
open Wormholes.Spatial Outward Outward.ComponentMaps Set
universe z k w
variable {Component : Type z} [Groupoid.{k} Component] {boundaryModel : Set ModelSpace} {sliceFunctor :
  Component ⥤ Slice sources boundaryModel}
  {B D R : Boundary.{w} Component}
local notation "componentGerm" => sliceFunctor ⋙ Slice.forget sources boundaryModel

variable (conjugation : sources.Conjugation) (hermitianData : Boundary.HermitianData Component) (sliceFunctor)
  (eb : hermitianData.bar ⋙ sliceFunctor = sliceFunctor ⋙ conjugation.sliceBar boundaryModel)
    (et : hermitianData.reverseArrowOfTime ⋙ sliceFunctor = sliceFunctor ⋙ Slice.reverseArrowOfTime sources
    boundaryModel)

include eb in
theorem bar_forget :
    hermitianData.bar ⋙ (componentGerm) = (componentGerm) ⋙ conjugation.germReflection.functor :=
  congrArg (fun P => P ⋙ Slice.forget sources boundaryModel) eb

def barComparison : hermitianData.bar ⋙ (componentGerm) ≅ (componentGerm) ⋙ conjugation.germReflection.functor :=
  eqToIso (bar_forget sliceFunctor conjugation hermitianData eb)

local notation "conjugationComparison" => barComparison sliceFunctor conjugation hermitianData eb

theorem bar_future : PreservesFuture (sliceFunctor := sliceFunctor) conjugation hermitianData.bar
    (conjugationComparison) := by
  intro i
  have h := Slice.carries_future (s := sliceFunctor.obj (hermitianData.bar.obj i))
    (t := conjugation.barSlice (sliceFunctor.obj i))
    (eqToHom (Functor.congr_obj eb i))
  erw [eqToHom_map] at h
  unfold barComparison
  erw [eqToIso.hom,eqToHom_app]
  exact h

theorem bar_twice :
    DoubleBar conjugation.germReflection hermitianData.bar (componentGerm)
      (conjugationComparison) conjugation.germBar_square hermitianData.bar_sq := by
  intro i
  simp only [barComparison,eqToIso.hom,eqToHom_app,eqToHom_map,eqToHom_trans]

theorem bar_reverseArrowOfTime (r : hermitianData.HermitianLaws) :
    (forgetArrowOfTime hermitianData sliceFunctor et).BarSquare r conjugation.germReflection
      (conjugationComparison) := by
  intro i
  simp only [forgetArrowOfTime,barComparison,eqToIso.hom,eqToHom_app,eqToHom_map,eqToHom_trans]

end Bordism

end Wormholes.Source.SmoothStack.GermRep
