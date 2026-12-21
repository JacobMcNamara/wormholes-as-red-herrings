module

public import Wormholes.SourceTimeLifts

/-!
# The 𝓧-isomorphism induced by a time translation on its domain

For a small t restrict translation by t to the open set on which both
the original point and its translate are in the chart. Its image is the
corresponding domain for −t. The given identification of 𝓧-structures
makes this an 𝓧-isomorphism between the two open 𝓧-manifolds.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.TimeTranslationLifts

open CategoryTheory Wormholes.Spatial.Germ GermRep

universe u v h v' u' b
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel} {SpatialFactor : Type b}
    [TopologicalSpace SpatialFactor]
  {M : Spacetime.{u} smoothModel} {c : M.ProductTimeCoordinate SpatialFactor} {N : sources.XManifold}
    {i : N.base ⟶ M}
  {hi : Function.Injective i.toFun} {ε : ℝ}
  (translationLifts : TimeTranslationLifts (sources := sources) c N i hi ε) (t : ℝ) (ht : |t| < ε)

theorem domain_lift :
    ∃! u : part N (c.domain i t) ⟶ part N (c.domain i (-t)),
      u.base = (c.domainIso i hi t).hom ∧ u ≫ enter N (c.domain i (-t)) = translationLifts.translateOnOverlap
        t ht :=
  factor_base (translationLifts.translateOnOverlap t ht) (enter N (c.domain i (-t))) (c.domainIso i hi t).hom
    ((c.domainIso_hom_incl i hi t).trans (translationLifts.base t ht).symm)

def domainIso : part N (c.domain i t) ≅ part N (c.domain i (-t)) := by
  have h := translationLifts.domain_lift t ht
  have : IsIso h.choose := (isIso_iff_base _).mpr (by
    rw [h.choose_spec.1.1]
    exact (c.domainIso i hi t).isIso_hom)
  exact asIso h.choose

theorem domainIso_hom_base : (translationLifts.domainIso t ht).hom.base = (c.domainIso i hi t).hom :=
  (translationLifts.domain_lift t ht).choose_spec.1.1

@[reassoc] theorem domainIso_hom_incl :
    (translationLifts.domainIso t ht).hom ≫ enter N (c.domain i (-t)) = translationLifts.translateOnOverlap
      t ht :=
  (translationLifts.domain_lift t ht).choose_spec.1.2

instance translateOnOverlap_mono : Mono (translationLifts.translateOnOverlap t ht) := by
  rw [← translationLifts.domainIso_hom_incl t ht]
  infer_instance

end Wormholes.Source.SmoothStack.TimeTranslationLifts
