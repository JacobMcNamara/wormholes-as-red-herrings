module

public import Wormholes.SourceTimePatch
public import Wormholes.SourceTimeLiftsLaws

/-!
# Local time translations preserving the 𝓧-structure (§3.2.1)

The paper assumes infinitesimal time translation symmetry. We
express it by the germ of a local one-parameter action. In time
coordinates, `translateOnOverlap t` is an 𝓧-preserving local
diffeomorphism (τ,x) ↦ (τ+t,x) defined where both points lie
in the chart. The composition law on triple overlaps includes
the identifications of 𝓧-structures.

Indexing these partial maps by t ∈ ℝ requires no complete flow.
If we start with |t| < ε we can restrict to |τ| < ε/2. The
other translation domains are then empty. See the construction in
`ShortTimeTranslations.extend` and `withTranslations_translateOnOverlap`.
There is no step integrating a derivation of an arbitrary sheaf.

The composition equation here concerns maps of 𝓧-manifolds.
Continuity of the induced maps of germs near t = 0 is specified
separately in `ContinuousGerm`. Together with continuity of descent,
it gives continuity of the class of S¹_β × B for β > 0 in (B.26).
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack

open CategoryTheory Wormholes.Spatial.Germ GermRep

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel} {N : sources.XManifold}
  {SpatialFactor : Type u} [TopologicalSpace SpatialFactor] {timeCoordinate :
    N.base.TimeCoordinate SpatialFactor}

/-- The partial action in a chosen time chart. For `comp`, use a
common test 𝓧-manifold Y on which the three times r, r+s and r+s+t
are defined. The first two equalities identify the intermediate and
initial maps. The conclusion compares the two final maps. -/
structure LocalTimeTranslations (N : sources.XManifold) (timeCoordinate :
    N.base.TimeCoordinate SpatialFactor) where
  translateOnOverlap : ∀ t, part N (timeCoordinate.domain t) ⟶ N
  coord : ∀ t (x : timeCoordinate.domain t), timeCoordinate.coord ((translateOnOverlap t).base x) =
    timeCoordinate.translate t x.val
  comp : ∀ {s t : ℝ} {Y : sources.XManifold} (a : Y ⟶ part N (timeCoordinate.domain s))
    (b : Y ⟶ part N (timeCoordinate.domain t)) (e : Y ⟶ part N (timeCoordinate.domain (s+t))),
    a ≫ translateOnOverlap s = b ≫ enter N (timeCoordinate.domain t) →
    a ≫ enter N (timeCoordinate.domain s) = e ≫ enter N (timeCoordinate.domain (s+t)) →
    b ≫ translateOnOverlap t = e ≫ translateOnOverlap (s+t)

namespace LocalTimeTranslations

variable (localTranslations : LocalTimeTranslations (sources := sources) N timeCoordinate)

include localTranslations in
theorem smooth : timeCoordinate.Smooth := fun t => ⟨(localTranslations.translateOnOverlap t).base,
    localTranslations.coord t⟩

/-- The map b is obtained by translating a by t on its domain. -/
def Translates (t : ℝ) {Y : sources.XManifold} (a b : Y ⟶ N) : Prop :=
  ∃ u : Y ⟶ part N (timeCoordinate.domain t), u ≫ enter N (timeCoordinate.domain t) = a ∧ u ≫
    localTranslations.translateOnOverlap t = b

variable [Nonempty N.base.space] [T2Space SpatialFactor] [SecondCountableTopology SpatialFactor]

theorem translateOnOverlap_base (t : ℝ) :
    (localTranslations.translateOnOverlap t).base =
      (timeCoordinate.chart localTranslations.smooth).translateOnOverlap (timeCoordinate.incl
      localTranslations.smooth) timeCoordinate.embedding.injective t := by
  let _ := Spacetime.mono_of_injective (timeCoordinate.incl localTranslations.smooth)
    timeCoordinate.embedding.injective
  apply (cancel_mono (timeCoordinate.incl localTranslations.smooth)).mp
  refine Eq.trans ?_ ((timeCoordinate.chart localTranslations.smooth).translateOnOverlap_base
    (timeCoordinate.incl localTranslations.smooth) timeCoordinate.embedding.injective t).symm
  exact Spacetime.hom_ext (localTranslations.coord t)

def lifts (ε : ℝ) : TimeTranslationLifts (sources := sources) (timeCoordinate.chart localTranslations.smooth) N
    (timeCoordinate.incl localTranslations.smooth) timeCoordinate.embedding.injective ε where
  translateOnOverlap t _ := localTranslations.translateOnOverlap t
  base t _ := localTranslations.translateOnOverlap_base t
  comp := fun _ _ _ => localTranslations.comp

def translationRelation : TranslationRelation (sources := sources) (timeCoordinate.chart localTranslations.smooth) N
    (timeCoordinate.incl localTranslations.smooth) where
  Translates t a b := localTranslations.Translates t a b
  base := by
    intro Y t a b h
    exact (localTranslations.lifts (|t|+1)).related_base (ht := lt_add_one _) h
  lift t a q he := (localTranslations.lifts (|t|+1)).exists_related t (lt_add_one _) a q he
  zero a := (localTranslations.lifts 1).zero one_pos a
  add := by
    intro Y s t a b z h k
    obtain ⟨ε,hε⟩ := exists_gt (max |s| (max |t| |s+t|))
    rw [max_lt_iff, max_lt_iff] at hε
    obtain ⟨hs,ht,hst⟩ := hε
    exact (localTranslations.lifts ε).add (hs := hs) (ht := ht) hst h k
  pre := by
    intro Y Z t a b h g
    exact (localTranslations.lifts (|t|+1)).pre (ht := lt_add_one _) h g

end LocalTimeTranslations
end Wormholes.Source.SmoothStack
