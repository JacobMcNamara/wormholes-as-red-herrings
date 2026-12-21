module

public import Wormholes.SourceContinuousGerm
public import Wormholes.SourceShortCylinderSymmetries
public import Wormholes.SourceShortCylinderFamily

/-!
# The limit of the boundary identifications as t ↓ 0

Compare the two boundary identifications of a short cylinder in
the *same* ambient 𝓧-manifold. Its initial slice is fixed. Its final
slice and the identification of 𝓧-structures there vary with t.
`BoundaryLimits` asks for families of germs with limits, and says
which 𝓧-isomorphism identifies the limiting germs. This formulation
does not require uniqueness of limits in a Hausdorff topology.

For a unitary isomorphism u, `BoundaryGermLimit` performs this test
using the chosen translations at either end. It follows from continuity
of those translations. SourceRelabeledCylinder deduces strong convergence of the corresponding
operators to û from the non-degeneracy condition (4.8).
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack

open CategoryTheory Wormholes.Spatial.Germ
open GermRep Set XLocalDiffeomorphTopology Filter
open scoped Topology

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
  {mapTopology : sources.XLocalDiffeomorphTopology}

namespace LocalTimeTranslations

variable {SpatialFactor : Type u} [TopologicalSpace SpatialFactor] {N : sources.XManifold} {timeCoordinate :
  N.base.TimeCoordinate SpatialFactor}
  {translations : LocalTimeTranslations (sources := sources) N timeCoordinate}
  [Nonempty N.base.space] [T2Space SpatialFactor] [SecondCountableTopology SpatialFactor]

/-- The final boundary identification is a germ into the fixed
ambient 𝓧-manifold. At t = 0 it extends by the initial inclusion. -/
theorem ContinuousGerm.extend_finish (a : translations.ContinuousGerm mapTopology) :
    letI := mapTopology.onGerms translations.zeroSlice N
    ∃ f : ℝ → GermInto translations.zeroSlice N, ContinuousAt f 0 ∧
      f 0 = sub N (subset_univ translations.zeroSlice.carrier) ∧
      ∀ t (h : translations.Short t), f t = finish h ≫ sub N (subset_univ _) := by
  classical
  let _ := mapTopology.onGerms translations.zeroSlice N
  obtain ⟨V,hv,k,hk⟩ := a
  let f : ℝ → GermInto translations.zeroSlice N := fun t =>
    if h : CanTranslate N timeCoordinate t translations.zeroSlice.carrier univ then translations.translateGerm
      h else sub N (subset_univ _)
  have eq (t : ℝ) (h : CanTranslate N timeCoordinate t translations.zeroSlice.carrier univ) : f t =
    translations.translateGerm h :=
    dite_eq_left h
  refine ⟨f,?_,(eq 0 (CanTranslate.zero (subset_univ _))).trans (translations.translateGerm_zero _),?_⟩
  · have onV : ContinuousOn f V := by
      rw [continuousOn_iff_continuous_domRestrict,
        show V.domRestrict f = (fun t => translations.translateGerm (k t)) from funext fun t => eq t (k t)]
      exact hk
    exact onV.continuousAt hv
  · intro t h
    have p : CanTranslate N timeCoordinate t translations.zeroSlice.carrier univ := by
      intro x hx
      obtain ⟨y,_,he⟩ := h.to_end x hx
      exact ⟨y,mem_univ _,he⟩
    exact (eq t p).trans (translations.translateGerm_sub h.to_end (subset_univ _) p).symm

end LocalTimeTranslations

namespace GermRep.Slice.TranslationCollar

variable {boundaryModel : Set ModelSpace} {X : Slice sources boundaryModel} {Y Z : sources.GermRep}
  (d : X.TranslationCollar)
local notation "germOf" => Functor.obj (germs sources)

/-- The germs f(t), g(t) map the fixed slice at time zero into the
fixed ambient spacetime. Precompose with the boundary identifications
i and o to obtain the initial and final maps. At t = 0 the unique
map making these two composites agree is o⁻¹ ∘ i. -/
def BoundaryLimits (mapTopology : sources.XLocalDiffeomorphTopology)
    (i : germOf Y ≅ germOf X.germRep) (o : germOf Z ≅ germOf X.germRep) : Prop :=
  letI := mapTopology.onGerms d.action.zeroSlice d.source
  ∃ f g : ℝ → GermInto d.action.zeroSlice d.source,
    Tendsto f (𝓝[>] 0) (𝓝 (f 0)) ∧ Tendsto g (𝓝[>] 0) (𝓝 (g 0)) ∧
    (∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ h : d.action.Short t,
      (i.hom ≫ (shortCylinder h).incomingMap) ≫ sub d.source (subset_univ _) =
        i.hom ≫ d.identifyZeroSlice.hom ≫ f t ∧
      (o.hom ≫ (shortCylinder h).outgoingMap) ≫ sub d.source (subset_univ _) =
        o.hom ≫ d.identifyZeroSlice.hom ≫ g t) ∧
    ∀ w : germOf Y ⟶ germOf Z,
      (w ≫ o.hom ≫ d.identifyZeroSlice.hom ≫ g 0 = i.hom ≫ d.identifyZeroSlice.hom ≫ f 0 ↔
        w = i.hom ≫ o.inv)

theorem boundaryLimits (a : d.action.ContinuousGerm mapTopology)
    (i : germOf Y ≅ germOf X.germRep) (o : germOf Z ≅ germOf X.germRep) :
    d.BoundaryLimits mapTopology (Y := Y) (Z := Z) i o := by
  let _ := mapTopology.onGerms d.action.zeroSlice d.source
  obtain ⟨g,hg,h0,he⟩ := a.extend_finish
  let v : GermInto d.zeroSlice d.source := sub d.source (subset_univ _)
  refine ⟨fun _ => v,g,tendsto_const_nhds,hg.continuousWithinAt.tendsto,?_,?_⟩
  · filter_upwards [d.small] with t ht
    refine ⟨ht,?_,?_⟩
    · change (i.hom ≫ d.identifyZeroSlice.hom ≫ LocalTimeTranslations.start ht) ≫ _ = _
      erw [Category.assoc,Category.assoc,LocalTimeTranslations.start,sub_comp]
      rfl
    · change (o.hom ≫ d.identifyZeroSlice.hom ≫ LocalTimeTranslations.finish ht) ≫ _ = _
      erw [Category.assoc,Category.assoc,he t ht]
      rfl
  · intro w
    have hv : Mono v := sub_mono _
    change w ≫ o.hom ≫ d.identifyZeroSlice.hom ≫ g 0 = i.hom ≫ d.identifyZeroSlice.hom ≫ v ↔ _
    erw [show g 0 = v from h0,← Category.assoc,← Category.assoc,← Category.assoc]
    constructor
    · intro h
      apply (cancel_mono o.hom).mp
      rw [Category.assoc,o.inv_hom_id,Category.comp_id]
      exact (cancel_mono d.identifyZeroSlice.hom).mp ((cancel_mono v).mp h)
    · rintro rfl
      simp only [Category.assoc,Iso.inv_hom_id_assoc]

end GermRep.Slice.TranslationCollar

namespace UnitaryStructure.Translations

open Wormholes.Spatial
universe w
variable {boundaryModel : Set ModelSpace} {unitaryStructure : UnitaryStructure.{u,v,h,v',u',w} sources
  boundaryModel}
  {B D : unitaryStructure.Boundaries} {translations : unitaryStructure.Translations}

/-- Compare in the time charts at either end, including the
permutation of connected components induced by u. -/
def BoundaryGermLimit (translations : unitaryStructure.Translations) (mapTopology :
    sources.XLocalDiffeomorphTopology) (u : B ⟶ D) : Prop :=
    ∀ i : B.Index,
      let x := B.piece i
      let y := D.piece (u.indexEquiv i)
      let e := (unitaryStructure.forgetHermitian ⋙ Slice.forget sources boundaryModel).mapIso (u.onPiece i)
      (translations.localAction x).BoundaryLimits mapTopology
        (Y := (unitaryStructure.forgetHermitian.obj x).germRep) (Z :=
          (unitaryStructure.forgetHermitian.obj y).germRep)
        (Iso.refl _) e.symm ∧
      (translations.localAction y).BoundaryLimits mapTopology
        (Y := (unitaryStructure.forgetHermitian.obj x).germRep) (Z :=
          (unitaryStructure.forgetHermitian.obj y).germRep)
        e (Iso.refl _)

/-- Both choices of time chart recover the same unitary isomorphism u. -/
theorem ContinuousTranslations.boundaryGermLimit (a : translations.ContinuousTranslations mapTopology)
    (u : B ⟶ D) :
    translations.BoundaryGermLimit mapTopology u := by
  intro i x y e
  exact ⟨(translations.localAction x).boundaryLimits (a x) _ _, (translations.localAction y).boundaryLimits
    (a y) _ _⟩

end UnitaryStructure.Translations
end Wormholes.Source.SmoothStack
