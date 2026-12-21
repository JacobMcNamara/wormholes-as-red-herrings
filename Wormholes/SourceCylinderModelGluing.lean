module

public import Wormholes.SourcePeriodicGluing
public import Wormholes.SourceCylinderModelTwist
public import Wormholes.SourceCylinderModelConnected

/-!
# Varying t with a fixed outgoing boundary isomorphism

A fixed change of the outgoing boundary identification preserves
the side of the final slice used in gluing. In particular the same
topological criterion applies with or without the twist θ_B.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.Bordism

open CategoryTheory Set Wormholes.Spatial Germ Outward Outward.ComponentMaps GeometricAmplitude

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
  {structureTopology : sources.XStructureTopology} (U : GluingTopology structureTopology)

namespace CylinderModel

variable {B : Boundary.{w} Component} {SpatialFactor : Type b} [TopologicalSpace SpatialFactor]
  [CompactSpace SpatialFactor]
  (cylinderModel : CylinderModel sliceFunctor B SpatialFactor) {forgetArrow : ForgetArrowOfTime hermitianData
    (sliceFunctor ⋙ Slice.forget sources boundaryModel)}
  (o : Reverses (sliceFunctor := sliceFunctor) forgetArrow)

include o in
theorem act_finish_omits (u : B ⟶ B) {t : ℝ} (ht : 0 < t) :
    OmitsSide (S := cylinderModel.translations.zeroSlice) (X := cylinderModel.translations.cylinderRegion t)
      (cylinderModel.act u ≫ cylinderModel.translations.finish ht)
        cylinderModel.translations.zeroSliceSides.future := by
  have h := cylinderModel.zeroSliceMap_omits ((cylinderModel.boundaryIdentifications ht).pull_outgoing o
    u).outgoing
  unfold zeroSliceMap at h
  erw [cylinderModel.desc_pull,cylinderModel.zeroSliceIdentification.inv_hom_id_assoc] at h
  exact h

include o in
theorem continuousOn_twisted [LocallyCompactSpace ModelSpace] (u : B ⟶ B)
    (hx : U.Short cylinderModel.translations.lengths) (d : ℝ → sources.ClosedIsoClass)
    (hd : ∀ {t : ℝ} (ht : 0 < t),
      ClosureClass (cylinderModel.act u ≫ cylinderModel.translations.finish ht)
        (cylinderModel.translations.start ht) (d t)) :
    letI := structureTopology.onStructures
    letI := finalTopology sources.classOf
    ContinuousOn d (Ioi 0) :=
  cylinderModel.translations.continuousOn_closures (cylinderModel.actionIso u) U hx d (fun ht =>
    cylinderModel.act_finish_omits o u ht) hd

end CylinderModel

/-- For each connected slice B require the class of C_B(β), as a
region with boundary identification, to depend continuously on β
for 0 < β < ε. The bound ε may depend on B. -/
def ConnectedModels.ShortLengths
    (W : ConnectedModels.{u,v,h,v',u',z,k,w,b} conjugation hermitianData sliceFunctor eb et) : Prop :=
  ∀ X : Component, U.Short (W.model X).translations.lengths

end Wormholes.Source.SmoothStack.GermRep.Bordism
