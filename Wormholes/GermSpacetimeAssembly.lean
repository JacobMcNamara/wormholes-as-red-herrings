module

public import Wormholes.GermSpacetimeSupertrace
public import Wormholes.GermSpacetimeUnion
public import Wormholes.SpatialBordismGluing

/-!
# Gluing for a sheaf of sets (§3.1)

Here an identification of 𝓧-structures is an equality after
pullback. Construct disjoint union, gluing and the super-trace
on 𝓧-isomorphism classes of compact regions with specified boundary.
Compatibility with conjugation and extension of the twists are
inputs to this construction.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Spacetime

open CategoryTheory Outward
open scoped Manifold

universe u v h w z
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sheaves : StructureSheaves.{_,u,w} (spaces.{u} smoothModel)} {action : Action (rule smoothModel) sheaves}
  {N : Type*} [Groupoid N] {Φ : N ⥤ StructuredRegion action}
  {boundaryModel : Set ModelSpace} {σ : ∀ i : N, Sides (Φ.obj i).region.carrier}
  {hermitianData : Boundary.HermitianData N} {forgetArrow : ForgetArrowOfTime hermitianData Φ}
  (o : RespectsArrowOfTime forgetArrow σ) {L : hermitianData.HermitianLaws}
  {regionConjugation : RegionConjugation (outgoingRegions.{u,v,h,w,z} boundaryModel σ).restriction
    (Boundary.map hermitianData.bar)}

/-- Combine the gluing constructions with the given twist and conjugation data. -/
def assembly [LocallyCompactSpace ModelSpace]
    (twistExtension : TwistExtends (outgoingRegions.{u,v,h,w,z} boundaryModel σ).restriction hermitianData)
    (conjugation : StructuredRegion action ≌ StructuredRegion action) (conjugateBoundaryIso :
      hermitianData.bar ⋙ Φ ≅ Φ ⋙ conjugation.functor)
    (compatible : forgetArrow.BarSquare L conjugation conjugateBoundaryIso)
    (respectsConjugation : (outgoingRegions boundaryModel σ).realization.RespectsConjugation regionConjugation
      conjugation conjugateBoundaryIso) :
    (outgoingRegions boundaryModel σ).realization.Assembly forgetArrow L regionConjugation
      (union boundaryModel σ) where
  twistExtension := twistExtension
  unions := unions boundaryModel σ
  closedUnderGluing := closed_under_gluing o boundaryModel
  closedUnderSupertrace := closed_under_supertrace o boundaryModel
  conjugation := conjugation
  conjugateBoundary := conjugateBoundaryIso
  compatible := compatible
  respectsConjugation := respectsConjugation

variable (S : (outgoingRegions boundaryModel σ).realization.Assembly forgetArrow L regionConjugation
  (union boundaryModel σ))

/-- Use the bordisms ∅ → ∅ themselves, with composition and adjoint, as the closed manifolds. -/
def canonicalClosedModel :
    letI := Realization.ClosedUnderGluing.closedMonoid S.closedUnderGluing (initial_empty o
      boundaryModel).choose_spec
    letI := Realization.Assembly.closedStar hermitianData L regionConjugation
    S.ClosedModel (BordismIsoClass (outgoingRegions boundaryModel σ).restriction hermitianData
      (Boundary.empty N) (Boundary.empty N)) :=
  S.canonical (initial_empty o boundaryModel).choose_spec

end Wormholes.Spatial.Germ.Spacetime
