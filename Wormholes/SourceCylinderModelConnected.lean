module

public import Wormholes.SourceTimeTranslationsComponentsSymmetry
public import Wormholes.SourceCylinderModelComponents
public import Wormholes.SourceCylinderModels

/-!
# Products with time translations from the connected components

A reflection and the identification with the conjugate product are
needed only on connected spatial manifolds. The two boundary identification equations paste with
the slice equations of the coproduct inclusions. There is no separate
assumption about pairs or about the empty boundary.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.Bordism

open CategoryTheory Wormholes.Spatial Wormholes.Spatial.Germ Outward Outward.ComponentMaps
    TimeTranslationsOnProduct

universe u v h v' u' z k w b
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel}
  {Component : Type z} [Groupoid.{k} Component] {boundaryModel : Set ModelSpace} {sliceFunctor :
    Component ⥤ Slice sources boundaryModel}
  {sourceConjugation : sources.Conjugation} {hermitianData : Boundary.HermitianData Component}
  {eb : hermitianData.bar ⋙ sliceFunctor = sliceFunctor ⋙ sourceConjugation.sliceBar boundaryModel}
    {et : hermitianData.reverseArrowOfTime ⋙ sliceFunctor = sliceFunctor ⋙ Slice.reverseArrowOfTime sources
    boundaryModel}

/-- For each connected spatial manifold take the product with time
translations. Require compatibility with ρ and conjugation, which
act on the time parameter by t ↦ −t and t ↦ t respectively. -/
structure ConnectedModels (sourceConjugation : sources.Conjugation) (hermitianData :
    Boundary.HermitianData Component)
    (sliceFunctor : Component ⥤ Slice sources boundaryModel) (eb : hermitianData.bar ⋙ sliceFunctor =
      sliceFunctor ⋙ sourceConjugation.sliceBar boundaryModel)
    (et : hermitianData.reverseArrowOfTime ⋙ sliceFunctor = sliceFunctor ⋙ Slice.reverseArrowOfTime sources
      boundaryModel) extends
    ConnectedCylinderModels.{u,v,h,v',u',z,k,w,b} sliceFunctor where
  reflect : ∀ X, (model X).translations.Reflect sourceConjugation
  hermitian : ∀ X, (model X).Hermitian sourceConjugation hermitianData eb et (reflect X)
  conjugate : ∀ X, (model (hermitianData.bar.obj X)).translations.Conjugate (model X).translations
    sourceConjugation
  compatibleBar : ∀ X, (model X).CompatibleBar sourceConjugation hermitianData eb (model (hermitianData.bar.obj
    X)) (conjugate X)

namespace ConnectedModels

variable (W : ConnectedModels.{u,v,h,v',u',z,k,w,b} sourceConjugation hermitianData sliceFunctor eb et)
  {B : Boundary.{w} Component} {translations₁ translations₂ : CompactTimeTranslations.{u,v,h,v',u',b} sources}

local notation "barB" => Functor.obj (Boundary.map hermitianData.bar)
local notation "conjugationComparison" => barComparison sliceFunctor sourceConjugation hermitianData eb

theorem single_hermitian (X : Component) :
    (W.model X).single.hom ≫ (W.reflect X).zeroSlice.hom =
      rhoGerm sourceConjugation hermitianData eb et X ≫ sourceConjugation.germBar.map (W.model X).single.hom :=
  ((W.model X).hermitian_iff sourceConjugation hermitianData eb et (W.reflect X)).mp (W.hermitian X) PUnit.unit

theorem single_bar (X : Component) :
    (W.model (hermitianData.bar.obj X)).single.hom ≫ (W.conjugate X).zeroSlice.hom =
      (conjugationComparison).hom.app X ≫ sourceConjugation.germBar.map (W.model X).single.hom :=
  congrFun (W.compatibleBar X) PUnit.unit

variable (q : Components (W.family B) translations₁)
  (p : Components (W.family ((Boundary.map hermitianData.bar).obj B)) translations₂)

def reflection : (W.cylinderModel q).translations.Reflect sourceConjugation :=
  q.reflect (fun i => W.reflect (B.piece i))

theorem hermitian_family :
    (W.cylinderModel q).Hermitian sourceConjugation hermitianData eb et (W.reflection q) := by
  apply ((W.cylinderModel q).hermitian_iff sourceConjugation hermitianData eb et _).mpr
  intro i
  rw [W.origin]
  erw [Category.assoc (W.model (B.piece i)).single.hom,
    q.reflect_zeroSlice (fun a => W.reflect (B.piece a)) i,
    ← Category.assoc, W.single_hermitian, Category.assoc, sourceConjugation.germBar.map_comp _
      (q.leg i).zeroSlice]
  rfl

def conjugation : (W.cylinderModel p).translations.Conjugate (W.cylinderModel q).translations
    sourceConjugation :=
  p.conjugate q (fun i => W.conjugate (B.piece i))

theorem bar_family :
    (W.cylinderModel q).CompatibleBar sourceConjugation hermitianData eb (W.cylinderModel p)
      (W.conjugation q p) := by
  funext i
  change (W.cylinderModel p).origin i ≫ (W.conjugation q p).zeroSlice.hom =
    (conjugationComparison).hom.app (B.piece i) ≫ sourceConjugation.germBar.map ((W.cylinderModel q).origin i)
  erw [W.origin p, W.origin q,
    Category.assoc (W.model (hermitianData.bar.obj (B.piece i))).single.hom,
    p.conjugate_zeroSlice q (fun a => W.conjugate (B.piece a)) i,
    ← Category.assoc, W.single_bar, Category.assoc, sourceConjugation.germBar.map_comp _ (q.leg i).zeroSlice]
  rfl

/-- Finite boundary data from arbitrary choices of coproducts. -/
def onComponents {total : Boundary.{w} Component → CompactTimeTranslations.{u,v,h,v',u',b} sources}
    (c : ∀ B, Components (W.family B) (total B)) :
    CylinderModels.{u,v,h,v',u',z,k,w,b} sourceConjugation hermitianData sliceFunctor eb et where
  space B := (total B).SpatialFactor
  model B := W.cylinderModel (c B)
  reflect B := W.reflection (c B)
  hermitian B := W.hermitian_family (c B)
  conjugate B := W.conjugation (c B) (c (barB B))
  compatibleBar B := W.bar_family (c B) (c (barB B))
  pair B D := W.pair (c B) (c D) (c (B.sum D))
  compatiblePair B D := W.compatiblePair (c B) (c D) (c (B.sum D))

/-- In particular the finite coproducts constructed by descent suffice. -/
def finite : CylinderModels.{u,v,h,v',u',z,k,w,b} sourceConjugation hermitianData sliceFunctor eb et :=
  W.onComponents (total := fun B => Components.total (W.family B))
    (fun B => Components.assemble (W.family B))

end ConnectedModels
end Wormholes.Source.SmoothStack.GermRep.Bordism
