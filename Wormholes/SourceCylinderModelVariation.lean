module

public import Wormholes.SourceSliceTranslations
public import Wormholes.SourceTraceComponentsAction
public import Wormholes.SourceTracePeriodicClass

/-!
# Families of 𝓧-structures on S¹_β × B (B.26)

For this quotient construction, test the dependence of time
translations on their parameter near the initial slice of each
component. Descent along the component inclusions gives the result
for their disjoint union. Composing translation by β with the lift
of θ_B gives the generator of the ℤ-action. The quotient represents
tr_Bord(C_B(β)). Compatibility of the topology with these charts gives
continuity of the 𝓧-isomorphism class for β > 0.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Set Wormholes.Spatial Germ TimeTranslationsOnProduct EnrichedXLocalDiffeomorphTopology
    GeometricAmplitude
open scoped ContDiff

universe u v h v' u' z k w b
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel} {conjugation : sources.Conjugation} {boundaryModel :
    Set ModelSpace}
  {mapTopology : sources.EnrichedXLocalDiffeomorphTopology} {l : ℕ∞}

theorem TimeTranslationsOnProduct.Components.locallyVaries {ι : Type w}
    {D : ι → CompactTimeTranslations.{u,v,h,v',u',b} sources} {compactTranslations :
      CompactTimeTranslations.{u,v,h,v',u',b} sources}
    (q : Components D compactTranslations) (h : ∀ i, mapTopology.LocallyVaries l (D i).translations.timeTranslation) :
    mapTopology.LocallyVaries l compactTranslations.translations.timeTranslation := by
  intro t x
  obtain ⟨i,y,rfl⟩ := q.cover x
  obtain ⟨U,a,⟨z,hz⟩,ha⟩ := h i t y
  refine ⟨U,a ≫ (q.leg i).app,⟨z,congrArg (q.leg i).app.base.toFun hz⟩,?_⟩
  refine (ha.comp (VariesAt.const (q.leg i).app)).congr (Filter.Eventually.of_forall ?_)
  intro s
  dsimp only
  rw [Category.assoc,(q.leg i).comm,Category.assoc]

namespace Bordism

variable {Component : Type z} [Groupoid.{k} Component] {sliceFunctor : Component ⥤ Slice sources boundaryModel}
  {hermitianData : Boundary.HermitianData Component} {eb : hermitianData.bar ⋙ sliceFunctor =
    sliceFunctor ⋙ conjugation.sliceBar boundaryModel}
  {et : hermitianData.reverseArrowOfTime ⋙ sliceFunctor = sliceFunctor ⋙ Slice.reverseArrowOfTime sources
    boundaryModel}

theorem ConnectedModels.locallyVaries
    (W : ConnectedModels.{u,v,h,v',u',z,k,w,b} conjugation hermitianData sliceFunctor eb et)
    (h : ∀ X, mapTopology.LocallyVaries l (W.model X).translations.timeTranslation)
      (B : Boundary.{w} Component) :
    mapTopology.LocallyVaries l (W.finite.model B).translations.timeTranslation :=
  (Components.assemble (W.family B)).locallyVaries fun i => h (B.piece i)

namespace CylinderModels

variable (cylinderModels : CylinderModels.{u,v,h,v',u',z,k,w,b} conjugation hermitianData sliceFunctor eb et)
  (B : Boundary.{w} Component)
  [LocallyCompactSpace ModelSpace]

def cylinderTraceClass : ℝ → sources.ClosedIsoClass := (cylinderModels.liftTwist B).periodicClass

theorem cylinderTraceClass_spec {t : ℝ} (ht : 0 < t) :
    ClosureClass (((cylinderModels.model B).sliceTwist hermitianData).hom ≫
      (cylinderModels.model B).translations.finish ht)
      ((cylinderModels.model B).translations.start ht) (cylinderModels.cylinderTraceClass B t) := by
  rw [← cylinderModels.thermalIdentification]
  exact (cylinderModels.liftTwist B).periodicClass_spec ht

theorem cylinderTraceClass_charted (h : mapTopology.LocallyVaries l (cylinderModels.model
    B).translations.timeTranslation) :
    mapTopology.Charted l (fun s : Ioi (0 : ℝ) => cylinderModels.cylinderTraceClass B s) :=
  (cylinderModels.liftTwist B).periodicClass_charted h

theorem cylinderTraceClass_continuous {structureTopology : sources.XStructureTopology}
    (hT : structureTopology.RespectsCharts mapTopology l)
    (h : mapTopology.LocallyVaries l (cylinderModels.model B).translations.timeTranslation) :
    letI := structureTopology.onStructures
    letI := finalTopology sources.classOf
    ContinuousOn (cylinderModels.cylinderTraceClass B) (Ioi 0) :=
  (cylinderModels.liftTwist B).periodicClass_continuous hT h

end CylinderModels
end Bordism

namespace Slice.Domain.Reflection.Translations

variable {D : Domain conjugation boundaryModel} {R : D.Reflection} (d : R.Translations)

def Regular (mapTopology : sources.EnrichedXLocalDiffeomorphTopology) (l : ℕ∞) : Prop :=
  ∀ X, (d.localAction X).translations.VariesNearZeroSlice mapTopology l

theorem varies (h : d.Regular mapTopology l) (hf : R.FixesSlices) (B : Boundary.{w} D.AdmissibleSlice) :
    mapTopology.LocallyVaries l ((d.finite hf).model B).translations.timeTranslation :=
  (d.connected hf).locallyVaries
    (fun X => (d.localAction X).translations.locallyVaries_extend (d.localAction X).patch.cover (h X)) B

theorem continuous_cylinderTraceClass [LocallyCompactSpace ModelSpace] {structureTopology :
    sources.XStructureTopology}
    (hT : structureTopology.RespectsCharts mapTopology l) (h : d.Regular mapTopology l) (hf : R.FixesSlices)
    (B : Boundary.{w} D.AdmissibleSlice) :
    letI := structureTopology.onStructures
    letI := finalTopology sources.classOf
    ContinuousOn ((d.finite hf).cylinderTraceClass B) (Ioi 0) :=
  (d.finite hf).cylinderTraceClass_continuous B hT (d.varies h hf B)

end Slice.Domain.Reflection.Translations
end Wormholes.Source.SmoothStack.GermRep
