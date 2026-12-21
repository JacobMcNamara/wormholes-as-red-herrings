module

public import Wormholes.GermBundleGluingComponents
public import Wormholes.GermBundleSupertrace
public import Wormholes.GermBundleTwist
public import Wormholes.GermBundleUnion
public import Wormholes.SpatialBordismGluing

/-!
# Gluing and the twist for discrete principal bundles

Suppose θ acts on the fibers over each spatial component by the same
central element of G. Its action then extends over every region.
Gluing and the super-trace use the specified bundle maps on the
boundary. Conjugation and compatibility with the Hermitian structure
are given separately.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.RegionWithBundle

open Filter
open scoped Topology

open Set TopologicalSpace CategoryTheory
open scoped Manifold ContDiff
universe u v h w
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
open Outward Outward.ComponentMaps Spacetime
universe z t
variable {sheaves : StructureSheaves.{_,u,w} (spaces.{u} smoothModel)} {action :
  Action (rule smoothModel) sheaves}
  {G : Type t} [Group G] {N : Type*} [Groupoid N] {Φ : N ⥤ RegionWithBundle action G}
  {A B C : Boundary.{z} N} {U V W : RegionWithBundle action G}
  {boundaryModel : Set ModelSpace} {σ : ∀ i : N, Sides (Φ.obj i).base.region.carrier}
  {a : ComponentMaps Φ A U} {b : ComponentMaps Φ B U} {c : ComponentMaps Φ B V} {d : ComponentMaps Φ C V}
  {hermitianData : Boundary.HermitianData N} {forgetArrow : ForgetArrowOfTime hermitianData Φ}

variable
  (o : Spacetime.RespectsArrowOfTime (baseInterface forgetArrow) σ) {L : hermitianData.HermitianLaws}
  {regionConjugation : RegionConjugation (outgoingRegions.{u,v,h,w,z,t} boundaryModel σ).restriction
    (Boundary.map hermitianData.bar)}

/-- Combine gluing for discrete principal bundles with the given action of conjugation and the twist. -/
def assembly [LocallyCompactSpace ModelSpace]
    (c : G) (hc : ∀ g : G, c * g = g * c)
    (twist_eq_central : ∀ i, Φ.map (hermitianData.twistIso.hom.app i) = centralMap c hc (Φ.obj i))
    (conjugation : RegionWithBundle action G ≌ RegionWithBundle action G) (conjugateBoundaryIso :
      hermitianData.bar ⋙ Φ ≅ Φ ⋙ conjugation.functor)
    (compatible : forgetArrow.BarSquare L conjugation conjugateBoundaryIso)
    (respectsConjugation : (outgoingRegions boundaryModel σ).realization.RespectsConjugation regionConjugation
      conjugation conjugateBoundaryIso) :
    (outgoingRegions boundaryModel σ).realization.Assembly forgetArrow L regionConjugation
      (union boundaryModel σ) where
  twistExtension := extends_of_central c hc (outgoingRegions boundaryModel σ) hermitianData twist_eq_central
  unions := unions boundaryModel σ
  closedUnderGluing := closed_under_gluing o boundaryModel
  closedUnderSupertrace := closed_under_supertrace o boundaryModel
  conjugation := conjugation
  conjugateBoundary := conjugateBoundaryIso
  compatible := compatible
  respectsConjugation := respectsConjugation

variable (S : (outgoingRegions boundaryModel σ).realization.Assembly forgetArrow L regionConjugation
  (union boundaryModel σ))

/-- Use the bordisms ∅ → ∅ themselves as closed manifolds, with composition and adjoint. -/
def canonicalClosedModel :
    letI := Realization.ClosedUnderGluing.closedMonoid S.closedUnderGluing (initial_empty o
      boundaryModel).choose_spec
    letI := Realization.Assembly.closedStar hermitianData L regionConjugation
    S.ClosedModel (BordismIsoClass (outgoingRegions boundaryModel σ).restriction hermitianData
      (Boundary.empty N) (Boundary.empty N)) :=
  S.canonical (initial_empty o boundaryModel).choose_spec

end Wormholes.Spatial.Germ.RegionWithBundle
