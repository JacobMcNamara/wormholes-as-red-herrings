module

public import Wormholes.SourceShortTimeCylinderModels

/-!
# Cylinder identities from comparisons on separate patches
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
universe b
variable {conjugation : sources.Conjugation} {hermitianData : Boundary.HermitianData Component}
  {eb : hermitianData.bar ⋙ sliceFunctor = sliceFunctor ⋙ conjugation.sliceBar boundaryModel}
    {et : hermitianData.reverseArrowOfTime ⋙ sliceFunctor = sliceFunctor ⋙ Slice.reverseArrowOfTime sources
    boundaryModel}
namespace ShortTimeCylinderModels
variable (W : ShortTimeCylinderModels.{u,v,h,v',u',z,k,w,b} conjugation hermitianData sliceFunctor eb et)
local notation "reversesArrow" => forgetArrowOfTime_reverses hermitianData sliceFunctor et

variable (r : hermitianData.HermitianLaws) {t : ℝ}
local notation "conjugationOnRegions" => regionConjugation sliceFunctor conjugation hermitianData eb

theorem cylinder_dagger (B : Boundary.{w} Component) (h : 0 < t) :
    dagger hermitianData r (conjugationOnRegions) ((W.model B).cylinder (reversesArrow) h) =
      (W.model B).cylinder (reversesArrow) h := by
  obtain ⟨a,j,hj⟩ := W.reflect B
  let U := (W.patch B).onBand a
  rw [W.independence B a h]
  exact U.extend.cylinder_dagger conjugation hermitianData eb et r j.extend (U.hermitian_extend conjugation
    hermitianData eb et j hj) h

theorem cylinder_bar (B : Boundary.{w} Component) (h : 0 < t) :
    Outward.bar hermitianData r (conjugationOnRegions) ((W.model B).cylinder (reversesArrow) h) =
      (W.model ((Boundary.map hermitianData.bar).obj B)).cylinder (reversesArrow) h := by
  obtain ⟨a,b,j,hj⟩ := W.conjugate B
  let U := (W.patch B).onBand a
  let V := (W.patch ((Boundary.map hermitianData.bar).obj B)).onBand b
  rw [W.independence B a h,W.independence _ b h]
  exact U.extend.cylinder_bar conjugation hermitianData eb et V.extend r j.conjugate
    (U.compatibleBar_extend conjugation hermitianData eb V j hj) h

theorem cylinder_pair (B D : Boundary.{w} Component) (h : 0 < t) :
    (W.model (B.sum D)).cylinder (reversesArrow) h =
      (Bordism.union sliceFunctor).tensor hermitianData ((W.model B).cylinder (reversesArrow) h)
        ((W.model D).cylinder (reversesArrow) h) := by
  obtain ⟨a,b,c,j,hj⟩ := W.pair B D
  let U := (W.patch B).onBand a
  let V := (W.patch D).onBand b
  let Z := (W.patch (B.sum D)).onBand c
  rw [W.independence B a h,W.independence D b h,W.independence _ c h]
  exact U.extend.cylinder_pair V.extend Z.extend (reversesArrow) j.extend (j.compatible hj) h

end ShortTimeCylinderModels

end Bordism

end Wormholes.Source.SmoothStack.GermRep
