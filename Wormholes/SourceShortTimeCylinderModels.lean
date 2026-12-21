module

public import Wormholes.SourceTimeLiftsRefine
public import Wormholes.SourceLocalCylinderModels

/-!
# Time translations on a neighborhood for small displacements

In this construction the chart near each B and the allowed time
displacement may be restricted. Compatibility with conjugation,
reflection and disjoint union is required only after restriction.
The resulting local cylinder models can be extended by descent.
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

namespace ShortTimeCylinderModel
variable {SpatialFactor : Type b} [TopologicalSpace SpatialFactor] (shortTimeModel :
  ShortTimeCylinderModel sliceFunctor B SpatialFactor)

structure Width where
  radius : ℝ
  pos : 0 < radius
  bound : radius + radius ≤ shortTimeModel.ε

def onBand (a : shortTimeModel.Width) : LocalCylinderModel sliceFunctor B SpatialFactor :=
    shortTimeModel.cylinderModel a.pos a.bound

end ShortTimeCylinderModel

structure ShortTimeCylinderModels (conjugation : sources.Conjugation) (hermitianData :
    Boundary.HermitianData Component)
    (sliceFunctor : Component ⥤ Slice sources boundaryModel) (eb : hermitianData.bar ⋙ sliceFunctor =
      sliceFunctor ⋙ conjugation.sliceBar boundaryModel)
    (et : hermitianData.reverseArrowOfTime ⋙ sliceFunctor = sliceFunctor ⋙ Slice.reverseArrowOfTime sources
      boundaryModel) where
  space : Boundary.{w} Component → Type b
  [top : ∀ B, TopologicalSpace (space B)]
  [compact : ∀ B, CompactSpace (space B)]
  patch : ∀ B, ShortTimeCylinderModel sliceFunctor B (space B)
  reflect : ∀ B, ∃ (a : (patch B).Width) (j : ((patch B).onBand a).Reflection conjugation),
    ((patch B).onBand a).Hermitian conjugation hermitianData eb et j
  conjugate : ∀ B, let U := patch ((Boundary.map hermitianData.bar).obj B);
    ∃ (a : (patch B).Width) (b : U.Width)
      (j : (U.onBand b).BarMap ((patch B).onBand a) conjugation (AddMonoidHom.id ℝ)),
      ((patch B).onBand a).CompatibleBar conjugation hermitianData eb (U.onBand b) j
  pair : ∀ B D, ∃ (a : (patch B).Width) (b : (patch D).Width) (c : (patch (B.sum D)).Width)
    (j : ((patch B).onBand a).Pair ((patch D).onBand b) ((patch (B.sum D)).onBand c)),
    ((patch B).onBand a).CompatiblePair ((patch D).onBand b) ((patch (B.sum D)).onBand c) j

attribute [instance] ShortTimeCylinderModels.top ShortTimeCylinderModels.compact

namespace ShortTimeCylinderModels
variable (W : ShortTimeCylinderModels.{u,v,h,v',u',z,k,w,b} conjugation hermitianData sliceFunctor eb et)
local notation "reversesArrow" => forgetArrowOfTime_reverses hermitianData sliceFunctor et

def width (B : Boundary.{w} Component) : (W.patch B).Width := (W.reflect B).choose

def model (B : Boundary.{w} Component) : CylinderModel sliceFunctor B (W.space B) :=
  ((W.patch B).onBand (W.width B)).extend

theorem independence (B : Boundary.{w} Component) (a : (W.patch B).Width) {t : ℝ} (h : 0 < t) :
    (W.model B).cylinder (reversesArrow) h = ((W.patch B).onBand a).extend.cylinder (reversesArrow) h :=
  (W.patch B).cylinder_radius (W.width B).pos (W.width B).bound a.pos (reversesArrow) a.bound h

include W in
theorem rho_fixed (i : Component) (x : (sliceFunctor.obj i).germRep.carrier) :
    conjugation.subsetHomeo (sliceFunctor.obj i).germRep
      (point (Y := conjugation.barGermRep.obj (sliceFunctor.obj i).germRep)
        (rhoGerm conjugation hermitianData eb et i) x) = x := by
  obtain ⟨a,j,h⟩ := W.reflect (Boundary.singleton i)
  let U := (W.patch (Boundary.singleton i)).onBand a
  exact U.extend.rho_fixed conjugation hermitianData eb et j.extend (U.hermitian_extend conjugation
    hermitianData eb et j h)
    PUnit.unit x

end ShortTimeCylinderModels


end Bordism

end Wormholes.Source.SmoothStack.GermRep
