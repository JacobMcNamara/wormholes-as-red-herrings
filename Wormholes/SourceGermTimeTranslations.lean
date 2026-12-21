module

public import Wormholes.SourceTimeAction
public import Wormholes.SourceGermPoints

/-!
# Time translations on germs of spacetime

`CanTranslate` is a condition on points. When the time-t translate of K
lies in L, restrict the 𝓧-preserving local diffeomorphism to obtain
a map of germs along K and L. The target may be larger than the image.
`translateGermIso` gives an 𝓧-isomorphism when the reverse inclusion also
holds for time −t.

`translateGerm_zero` and `translateGerm_comp` are equalities of maps of germs, including
the identification of 𝓧-structures. They follow from the action on
the overlap in SourceTimeAction.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack

open CategoryTheory Wormholes.Spatial.Germ Wormholes.Spatial
open GermRep TopologicalSpace Set

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}
namespace LocalTimeTranslations

variable {SpatialFactor : Type u} [TopologicalSpace SpatialFactor] {N : sources.XManifold} {timeCoordinate :
  N.base.TimeCoordinate SpatialFactor}
  (translations : LocalTimeTranslations (sources := sources) N timeCoordinate)
variable {K L R : Set N.base.space} {s t : ℝ}
local notation "germFunctor" => germs sources
local notation "germOf" => Functor.obj (germs sources)
local notation "germOn" => onSet N


def CanTranslate (N : sources.XManifold) (timeCoordinate : N.base.TimeCoordinate SpatialFactor)
    (t : ℝ) (K L : Set N.base.space) : Prop :=
  ∀ x ∈ K, ∃ y ∈ L, timeCoordinate.coord y = timeCoordinate.translate t x

theorem CanTranslate.in_domain (h : CanTranslate N timeCoordinate t K L) : K ⊆ timeCoordinate.domain t := by
  intro x hx
  obtain ⟨y,_,e⟩ := h x hx
  exact ⟨y,e⟩

def translationChart (h : CanTranslate N timeCoordinate t K L) : Chart N K (germOn L) where
  dom := timeCoordinate.domain t
  covers := h.in_domain
  app := translations.translateOnOverlap t
  valid x hx := by
    obtain ⟨y,hy,e⟩ := h x.val hx
    have eq := timeCoordinate.embedding.injective ((translations.coord t x).trans e.symm)
    exact eq.symm ▸ hy

/-- The map of germs induced by translation by t. The hypothesis
states that translation is defined along K and takes K into L. -/
def translateGerm (h : CanTranslate N timeCoordinate t K L) : germOf (germOn K) ⟶ germOf (germOn L) :=
    (translations.translationChart h).germ

theorem translateGerm_coord (h : CanTranslate N timeCoordinate t K L) (x : (germOn K).carrier) :
    timeCoordinate.coord (point (translations.translateGerm h) x).val = timeCoordinate.translate t x.val := by
  let y : (germOn K).patch (timeCoordinate.domain t) |>.carrier := ⟨⟨x.val,h.in_domain x.property⟩,x.property⟩
  have he := point_of_rep (translations.translateGerm h) _ _ (translations.translationChart h).incl_germ y
  exact (congrArg (fun z : (germOn L).carrier => timeCoordinate.coord z.val) he).trans (translations.coord t _)

theorem translateGerm_inj (h : CanTranslate N timeCoordinate t K L) : Function.Injective (point
    (translations.translateGerm h)) := by
  intro x y e
  apply Subtype.ext
  apply (timeCoordinate.open_translate t).injective
  rw [← translations.translateGerm_coord h x,← translations.translateGerm_coord h y,e]

theorem map_translateGerm {X : sources.GermRep} (p : X ⟶ germOn K) (q : X ⟶ germOn L)
    (h : CanTranslate N timeCoordinate t K L) (e : translations.Translates t p.arrow q.arrow) :
    (germFunctor).map p ≫ translations.translateGerm h = (germFunctor).map q := by
  obtain ⟨u,hu,he⟩ := e
  let v : X ⟶ (germOn K).patch (timeCoordinate.domain t) := ⟨u,by
    intro x hx
    change (u ≫ enter N (timeCoordinate.domain t)).base x ∈ K
    rw [hu]
    exact p.valid hx⟩
  have e₁ : v ≫ (germOn K).incl (timeCoordinate.domain t) = p := hom_ext hu
  have e₂ : v ≫ (translations.translationChart h).leg = q := hom_ext he
  rw [← e₁,Functor.map_comp,Category.assoc]
  erw [(translations.translationChart h).incl_germ,← Functor.map_comp,e₂]

theorem CanTranslate.zero (h : K ⊆ L) : CanTranslate N timeCoordinate 0 K L :=
  fun x hx => ⟨x,h hx,by simp [Spacetime.TimeCoordinate.translate]⟩

variable [Nonempty N.base.space] [T2Space SpatialFactor] [SecondCountableTopology SpatialFactor]

theorem translateGerm_zero (h : K ⊆ L) :
    translations.translateGerm (CanTranslate.zero h) = sub N h := by
  let q := enlarge N h
  have k : translations.Translates 0 (𝟙 (germOn K) : germOn K ⟶ germOn K).arrow q.arrow :=
    translations.translationRelation.zero (𝟙 _)
  have e := translations.map_translateGerm (𝟙 (germOn K)) q (CanTranslate.zero h) k
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at e
  exact e

theorem translateGerm_comp (h : CanTranslate N timeCoordinate s K L) (k : CanTranslate N timeCoordinate t L R)
    (p : CanTranslate N timeCoordinate (s+t) K R) :
    translations.translateGerm h ≫ translations.translateGerm k = translations.translateGerm p := by
  let a := translations.translationChart h
  let b := translations.translationChart k
  obtain ⟨D,l,hl,r,e⟩ := pull_shrink a.leg ((germOn L).incl b.dom) ((germOn L).incl_shrink _ b.covers)
  have ha : translations.translationRelation.Translates s (l ≫ (germOn K).incl a.dom).arrow (l ≫ a.leg).arrow :=
    ⟨l.arrow,rfl,rfl⟩
  have hb : translations.translationRelation.Translates t (r ≫ (germOn L).incl b.dom).arrow (r ≫ b.leg).arrow :=
    ⟨r.arrow,rfl,rfl⟩
  rw [e] at ha
  have he := translations.map_translateGerm _ _ p (translations.translationRelation.add ha hb)
  let _ := shrink_iso _ ((shrink sources).comp_mem _ _ hl ((germOn K).incl_shrink _ a.covers))
  apply (cancel_epi ((germFunctor).map (l ≫ (germOn K).incl a.dom))).mp
  rw [he,Functor.map_comp,Category.assoc]
  erw [a.incl_germ_assoc,← Category.assoc,← Functor.map_comp,e,Functor.map_comp,Category.assoc,
    b.incl_germ,Functor.map_comp]

theorem translateGerm_add (h : CanTranslate N timeCoordinate s K L) (k : CanTranslate N timeCoordinate t L R)
    {u : ℝ} (p : CanTranslate N timeCoordinate u K R) (e : s+t = u) :
    translations.translateGerm h ≫ translations.translateGerm k = translations.translateGerm p := by
  subst u
  exact translations.translateGerm_comp h k p

theorem translateGerm_sub (h : CanTranslate N timeCoordinate s K L) (k : L ⊆ R)
    (p : CanTranslate N timeCoordinate s K R) :
    translations.translateGerm h ≫ sub N k = translations.translateGerm p := by
  rw [← translations.translateGerm_zero k,translations.translateGerm_add h (CanTranslate.zero k) p (add_zero _)]

theorem sub_translateGerm (h : K ⊆ L) (k : CanTranslate N timeCoordinate s L R)
    (p : CanTranslate N timeCoordinate s K R) :
    sub N h ≫ translations.translateGerm k = translations.translateGerm p := by
  rw [← translations.translateGerm_zero h,translations.translateGerm_add (CanTranslate.zero h) k p (zero_add _)]

/-- If translation by −t takes L back into K, the map of germs
is an 𝓧-isomorphism. -/
def translateGermIso (h : CanTranslate N timeCoordinate t K L) (k : CanTranslate N timeCoordinate (-t) L K) :
    germOf (germOn K) ≅ germOf (germOn L) where
  hom := translations.translateGerm h
  inv := translations.translateGerm k
  hom_inv_id := by
    rw [translations.translateGerm_add h k (CanTranslate.zero (Subset.refl K)) (add_neg_cancel _),
      translations.translateGerm_zero (Subset.refl K),sub_refl]
  inv_hom_id := by
    rw [translations.translateGerm_add k h (CanTranslate.zero (Subset.refl L)) (neg_add_cancel _),
      translations.translateGerm_zero (Subset.refl L),sub_refl]

end LocalTimeTranslations
end Wormholes.Source.SmoothStack
