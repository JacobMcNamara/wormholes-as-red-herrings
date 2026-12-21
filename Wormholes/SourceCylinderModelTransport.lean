module

public import Wormholes.SourceTimeTranslationsTransport
public import Wormholes.SourceCylinderModelCompare
public import Wormholes.SourceCylinderModelBar
public import Wormholes.SourceShortTimeCylinderModels

/-!
# Comparing products with time translations by a map fixing the initial slice

An inclusion between products with the same identification at time zero is
invertible. In particular all usable widths of a neighborhood with time translations
give comparable products. This lets a comparison with the conjugate
product use bands independent of those used to construct reflections.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.Bordism

open CategoryTheory Wormholes.Spatial Wormholes.Spatial.Germ Outward Outward.ComponentMaps

universe u v h v' u' z k w b c d e
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel}
  {Component : Type z} [Groupoid.{k} Component] {boundaryModel : Set ModelSpace} {sliceFunctor :
    Component ⥤ Slice sources boundaryModel}
  {B : Boundary.{w} Component}
  {SpatialFactor : Type b} {Q : Type c} {P' : Type d} {Q' : Type e}
  [TopologicalSpace SpatialFactor] [TopologicalSpace Q] [TopologicalSpace P'] [TopologicalSpace Q']

local notation "componentGerm" => sliceFunctor ⋙ Slice.forget sources boundaryModel

namespace CylinderModel

structure Comparison (cylinderModel₁ : CylinderModel sliceFunctor B SpatialFactor) (cylinderModel₂ :
    CylinderModel sliceFunctor B Q) where
  leg : cylinderModel₁.translations.Inclusion cylinderModel₂.translations
  preservesZeroSlice : post (componentGerm) cylinderModel₁.origin leg.zeroSlice = cylinderModel₂.origin

namespace Comparison

variable {cylinderModel₁ : CylinderModel sliceFunctor B SpatialFactor} {cylinderModel₂ :
  CylinderModel sliceFunctor B Q} (j : cylinderModel₁.Comparison cylinderModel₂)

instance isIso : IsIso j.leg.app := cylinderModel₁.app_isIso cylinderModel₂ j.leg j.preservesZeroSlice

def symm : cylinderModel₂.Comparison cylinderModel₁ where
  leg := j.leg.inverse
  preservesZeroSlice := by
    rw [← j.preservesZeroSlice, ← post_comp, j.leg.zeroSlice_inverse, post_id]

def trans {cylinderModel₃ : CylinderModel sliceFunctor B P'} (k : cylinderModel₂.Comparison cylinderModel₃) :
    cylinderModel₁.Comparison cylinderModel₃ where
  leg := j.leg.comp k.leg
  preservesZeroSlice := by rw [TimeTranslationsOnProduct.Inclusion.comp_zeroSlice, post_comp, j.preservesZeroSlice, k.preservesZeroSlice]

variable {conjugation : sources.Conjugation} {hermitianData : Boundary.HermitianData Component}
  {eb : hermitianData.bar ⋙ sliceFunctor = sliceFunctor ⋙ conjugation.sliceBar boundaryModel}
  {cylinderModel₁' : CylinderModel sliceFunctor ((Boundary.map hermitianData.bar).obj B) P'}
  {cylinderModel₂' : CylinderModel sliceFunctor ((Boundary.map hermitianData.bar).obj B) Q'}

/-- A comparison at the chosen widths from one at any other widths. -/
theorem compatibleBar (i : cylinderModel₂'.Comparison cylinderModel₁')
    (r : cylinderModel₁'.translations.Conjugate cylinderModel₁.translations conjugation)
    (h : cylinderModel₁.CompatibleBar conjugation hermitianData eb cylinderModel₁' r) :
    cylinderModel₂.CompatibleBar conjugation hermitianData eb cylinderModel₂' (r.transport i.leg j.leg) := by
  unfold CompatibleBar at h ⊢
  erw [r.transport_zeroSlice, post_comp, i.preservesZeroSlice, post_comp, h, post_conjugate,
    j.preservesZeroSlice]

end Comparison
end CylinderModel

namespace ShortTimeCylinderModel
variable (cylinderModel₁ : ShortTimeCylinderModel sliceFunctor B SpatialFactor) (a b : cylinderModel₁.Width)

def compareLE (p : a.radius ≤ b.radius) :
    (cylinderModel₁.onBand a).extend.Comparison (cylinderModel₁.onBand b).extend := by
  let j := cylinderModel₁.inclusion cylinderModel₁.translationLifts a.pos a.bound b.pos b.bound p
    (cylinderModel₁.translationLifts.agree_refl a.radius)
  exact ⟨j.extend, (cylinderModel₁.onBand a).extend_origin_eq (cylinderModel₁.onBand b) j
    (cylinderModel₁.inclusion_origin cylinderModel₁.translationLifts a.pos a.bound b.pos b.bound p
      (cylinderModel₁.translationLifts.agree_refl a.radius))⟩

def compare : (cylinderModel₁.onBand a).extend.Comparison (cylinderModel₁.onBand b).extend :=
  if h : a.radius ≤ b.radius then cylinderModel₁.compareLE a b h
  else (cylinderModel₁.compareLE b a (le_of_not_ge h)).symm

end ShortTimeCylinderModel

end Wormholes.Source.SmoothStack.GermRep.Bordism
