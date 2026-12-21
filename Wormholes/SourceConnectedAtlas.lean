module

public import Wormholes.SourceCylinderModelConnected
public import Wormholes.SourceCylinderModelTransport
public import Wormholes.SourceCylinderModelReindex

/-!
# Local translations and comparisons on connected germs suffice

The 𝓧-structure around each connected spatial slice is defined only on a patch.
A reflection and a comparison with the conjugate patch can all use
different widths. Extend them before taking coproducts. No translations,
comparisons or chosen ordering for a disconnected object are needed.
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
  {conjugation : sources.Conjugation} {hermitianData : Boundary.HermitianData Component}
  {eb : hermitianData.bar ⋙ sliceFunctor = sliceFunctor ⋙ conjugation.sliceBar boundaryModel}
    {et : hermitianData.reverseArrowOfTime ⋙ sliceFunctor = sliceFunctor ⋙ Slice.reverseArrowOfTime sources
    boundaryModel}

structure ConnectedAtlas (conjugation : sources.Conjugation) (hermitianData : Boundary.HermitianData Component)
    (sliceFunctor : Component ⥤ Slice sources boundaryModel) (eb : hermitianData.bar ⋙ sliceFunctor =
      sliceFunctor ⋙ conjugation.sliceBar boundaryModel)
    (et : hermitianData.reverseArrowOfTime ⋙ sliceFunctor = sliceFunctor ⋙ Slice.reverseArrowOfTime sources
      boundaryModel) where
  space : Component → Type b
  [top : ∀ X, TopologicalSpace (space X)]
  [compact : ∀ X, CompactSpace (space X)]
  patch : ∀ X, ShortTimeCylinderModel sliceFunctor (Boundary.singleton.{w} X) (space X)
  reflect : ∀ X, ∃ (a : (patch X).Width) (j : ((patch X).onBand a).Reflection conjugation),
    ((patch X).onBand a).Hermitian conjugation hermitianData eb et j
  conjugate : ∀ X, let U := patch (hermitianData.bar.obj X);
    ∃ (a : (patch X).Width) (b : U.Width)
      (j : (U.onBand b).BarMap ((patch X).onBand a) conjugation (AddMonoidHom.id ℝ)),
      ((patch X).onBand a).CompatibleBar conjugation hermitianData eb (U.onBand b) j

attribute [instance] ConnectedAtlas.top ConnectedAtlas.compact

namespace ConnectedAtlas
variable (W : ConnectedAtlas.{u,v,h,v',u',z,k,w,b} conjugation hermitianData sliceFunctor eb et)
local notation "reversesArrow" => forgetArrowOfTime_reverses hermitianData sliceFunctor et

def width (X : Component) : (W.patch X).Width := (W.reflect X).choose

def band (X : Component) : LocalCylinderModel sliceFunctor (Boundary.singleton.{w} X) (W.space X) :=
  (W.patch X).onBand (W.width X)

def reflection (X : Component) : (W.band X).Reflection conjugation := (W.reflect X).choose_spec.choose

theorem hermitian (X : Component) : (W.band X).Hermitian conjugation hermitianData eb et (W.reflection X) :=
  (W.reflect X).choose_spec.choose_spec

/-- The bar comparison on the two bands chosen by the reflections. -/
theorem bar_exists (X : Component) :
    ∃ j : (W.band (hermitianData.bar.obj X)).extend.translations.Conjugate (W.band X).extend.translations
      conjugation,
      (W.band X).extend.CompatibleBar conjugation hermitianData eb (W.band (hermitianData.bar.obj X)).extend
        j := by
  obtain ⟨a,b,j,h⟩ := W.conjugate X
  let f := (W.patch X).compare a (W.width X)
  let g := (W.patch (hermitianData.bar.obj X)).compare (W.width (hermitianData.bar.obj X)) b
  have hj := ((W.patch X).onBand a).compatibleBar_extend conjugation hermitianData eb
    ((W.patch (hermitianData.bar.obj X)).onBand b) j h
  exact ⟨_, f.compatibleBar g j.conjugate hj⟩

def connected : ConnectedModels.{u,v,h,v',u',z,k,w,b} conjugation hermitianData sliceFunctor eb et where
  space := W.space
  model X := (W.band X).extend
  reflect X := (W.reflection X).extend
  hermitian X := (W.band X).hermitian_extend conjugation hermitianData eb et (W.reflection X) (W.hermitian X)
  conjugate X := (W.bar_exists X).choose
  compatibleBar X := (W.bar_exists X).choose_spec

def finite : CylinderModels.{u,v,h,v',u',z,k,w,b} conjugation hermitianData sliceFunctor eb et :=
    W.connected.finite

/-- For a single component, assembling the cylinder by disjoint union
or extending the chosen local time translations from any admissible
band gives the same bordism class for every β > 0. -/
theorem singleton_cylinder (X : Component) (a : (W.patch X).Width) {t : ℝ} (ht : 0 < t) :
    (W.finite.model (Boundary.singleton X)).cylinder (reversesArrow) ht =
      ((W.patch X).onBand a).extend.cylinder (reversesArrow) ht := by
  let q := Components.assemble (W.connected.family (Boundary.singleton X))
  exact (W.connected.singleton_cylinder (reversesArrow) X q ht).symm.trans
    ((W.patch X).cylinder_radius (W.width X).pos (W.width X).bound a.pos (reversesArrow) a.bound ht)

theorem reindex {B D : Boundary.{w} Component} (e : B.Index ≃ D.Index)
    (h : ∀ i, B.piece i = D.piece (e i)) :
    ∃ u : B ⟶ D, ∀ {t : ℝ} (ht : 0 < t),
      change hermitianData u u ((W.finite.model B).cylinder (reversesArrow) ht) =
        (W.finite.model D).cylinder (reversesArrow) ht :=
  W.connected.cylinder_reindex (reversesArrow) (Components.assemble (W.connected.family B))
    (Components.assemble (W.connected.family D)) e h

include W in
theorem rho_fixed (X : Component) (x : (sliceFunctor.obj X).germRep.carrier) :
    conjugation.subsetHomeo (sliceFunctor.obj X).germRep
      (point (Y := conjugation.barGermRep.obj (sliceFunctor.obj X).germRep)
        (rhoGerm conjugation hermitianData eb et X) x) = x :=
  W.finite.rho_fixed X x

end ConnectedAtlas
end Wormholes.Source.SmoothStack.GermRep.Bordism
