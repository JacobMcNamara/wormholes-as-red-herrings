module

public import Wormholes.SourceSliceAction
public import Wormholes.SourceSliceConnected
public import Wormholes.SourceReflectionConjugation

/-!
# Equivariant local time translations give all cylinder models

Translations are specified on a neighborhood in each connected 𝓧-manifold.
Reflection reverses their parameter. Conjugation preserves it. These
are equations of germs over the chosen slices. The geometric products,
the identifications on finite slices and the two compatibility conditions at time zero are
constructed below.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.Slice.Domain.Reflection

open CategoryTheory Wormholes.Spatial Bordism

universe u v h v' u' w
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel} {sourceConjugation : sources.Conjugation} {boundaryModel :
    Set ModelSpace}
  {D : Domain sourceConjugation boundaryModel} {R : D.Reflection}

/-- Specialize to the case in which all spatial 𝓧-isomorphisms in the chosen domain preserve the chosen Hermitian structures. -/
abbrev Translations (R : D.Reflection) :=
  Slice.TranslationsFor D.inclusion sourceConjugation D.bar R.germ (fun _ => Iso.refl _)

namespace Translations

variable (d : R.Translations) (hf : R.FixesSlices)

abbrev patch (X : D.AdmissibleSlice) :=
  cylinderModelOfCollar.{u,v,h,v',u',_,_,w} D.inclusion X (d.localAction X)

local notation "δ" => barComparison D.inclusion sourceConjugation R.data R.eb

include hf in
theorem reflection (X : D.AdmissibleSlice) :
    ∃ j : (patch.{u,v,h,v',u',w} d X).extend.translations.Reflect sourceConjugation,
      (patch.{u,v,h,v',u',w} d X).extend.Hermitian sourceConjugation R.data R.eb R.et j := by
  let a := d.localAction X
  let e := a.inCharts a sourceConjugation (R.germ X)
  have h₀ : FixesSubset sourceConjugation (R.germ X).hom := hf X
  have hp : FixesSubset sourceConjugation e.hom :=
    h₀.transport a.identifyZeroSlice (a.identifyZeroSlice_inCharts a sourceConjugation (R.germ X))
  obtain ⟨j,hj⟩ := (patch.{u,v,h,v',u',w} d X).reflect_of_equivariant sourceConjugation e hp (d.reverse X)
  refine ⟨j,((patch.{u,v,h,v',u',w} d X).extend.hermitian_iff sourceConjugation R.data R.eb R.et j).mpr ?_⟩
  intro i
  change (patch.{u,v,h,v',u',w} d X).extend.origin i ≫ j.zeroSlice.hom =
    rhoGerm sourceConjugation R.data R.eb R.et X ≫ sourceConjugation.germBar.map ((patch.{u,v,h,v',u',w} d
      X).extend.origin i)
  erw [R.rhoGerm_eq, cylinderModelOfCollar_extend_origin, Category.assoc, hj,
    ← Category.assoc, a.identifyZeroSlice_inCharts a sourceConjugation (R.germ X), Category.assoc,
    sourceConjugation.germBar.map_comp]
  rfl

theorem conjugation (X : D.AdmissibleSlice) :
    ∃ j : (patch.{u,v,h,v',u',w} d (D.bar.obj X)).extend.translations.Conjugate (patch.{u,v,h,v',u',w} d
      X).extend.translations sourceConjugation,
      (patch.{u,v,h,v',u',w} d X).extend.CompatibleBar sourceConjugation R.data R.eb (patch.{u,v,h,v',u',w} d
        (D.bar.obj X)).extend j := by
  let a := d.localAction (D.bar.obj X)
  let b := d.localAction X
  let e := a.inCharts b sourceConjugation (Iso.refl _)
  obtain ⟨j,hj⟩ := (patch.{u,v,h,v',u',w} d (D.bar.obj X)).conjugate_of_equivariant (patch.{u,v,h,v',u',w}
    d X) sourceConjugation e (d.bar X)
  refine ⟨j,?_⟩
  funext i
  change (patch.{u,v,h,v',u',w} d (D.bar.obj X)).extend.origin i ≫ j.zeroSlice.hom =
    (δ).hom.app X ≫ sourceConjugation.germBar.map ((patch.{u,v,h,v',u',w} d X).extend.origin i)
  erw [cylinderModelOfCollar_extend_origin,cylinderModelOfCollar_extend_origin,Category.assoc,hj,
    ← Category.assoc,a.identifyZeroSlice_inCharts b sourceConjugation
      (Iso.refl _),Category.assoc,sourceConjugation.germBar.map_comp]
  rfl

def connected : ConnectedModels.{u,v,h,v',u',_,_,w,u} sourceConjugation R.data D.inclusion R.eb R.et where
  space X := X.obj.germRep.carrier
  compact X := isCompact_iff_compactSpace.mp X.obj.compact
  model X := (patch.{u,v,h,v',u',w} d X).extend
  reflect X := (d.reflection hf X).choose
  hermitian X := (d.reflection hf X).choose_spec
  conjugate X := (d.conjugation X).choose
  compatibleBar X := (d.conjugation X).choose_spec

def finite : CylinderModels.{u,v,h,v',u',_,_,w,u} sourceConjugation R.data D.inclusion R.eb R.et :=
  (d.connected hf).finite

theorem involutive (h : R.ConjugatesReflection) (B : Boundary.{w} D.AdmissibleSlice) :
    ((d.finite hf).reflect B).Involutive :=
  (R.hermitianLaws_iff_finite (d.finite hf)).mp (R.conjugatesReflection_iff.mp h) B

end Translations
end Wormholes.Source.SmoothStack.GermRep.Slice.Domain.Reflection
