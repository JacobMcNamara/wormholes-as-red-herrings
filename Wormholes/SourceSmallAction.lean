module

public import Wormholes.SourceSliceTimeCollar

/-!
# Time translations specified only near zero

On a sufficiently narrow patch all translations with larger time
displacement have empty domain. Empty descent gives exactly one
choice there, and the composition law is automatic in those cases.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack

open CategoryTheory CategoryTheory.Limits TopologicalSpace Wormholes.Spatial.Germ GermRep

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel} {N : sources.XManifold}
  {SpatialFactor : Type u} [TopologicalSpace SpatialFactor] {timeCoordinate :
    N.base.TimeCoordinate SpatialFactor}


/-- An 𝓧-manifold with no points is initial, without a preferred
presentation of its underlying empty manifold. -/
def initialOfEmpty (Y : sources.XManifold) (h : IsEmpty Y.base.space) : IsInitial Y := by
  let _ := h
  have cover : (⊥ : Sieve Y.base) ∈ Spacetime.site smoothModel Y.base :=
    (Spacetime.mem_site_iff _).mpr fun x => isEmptyElim x
  letI : ∀ a b : sources.XStructure Y.base, Unique (a ⟶ b) :=
    fun a b => (FullDescent.unique (F := sources.value) cover a b).some
  let e : IsInitial Y.base :=
    IsInitial.ofUniqueHom (fun _ => ⟨isEmptyElim,fun x => isEmptyElim x⟩)
      (fun _ _ => Spacetime.hom_ext fun x => isEmptyElim x)
  refine IsInitial.ofUniqueHom (fun Z => ⟨e.to Z.base,default⟩) ?_
  intro Z f
  exact Pseudofunctor.CoGrothendieck.Hom.ext _ _ (e.hom_ext _ _) (Subsingleton.elim _ _)

/-- A representative of the time symmetry with a bound on the parameter. -/
structure ShortTimeTranslations (N : sources.XManifold) (timeCoordinate : N.base.TimeCoordinate SpatialFactor)
    (ε : ℝ) where
  translateOnOverlap : ∀ t : ℝ, |t| < ε → (part N (timeCoordinate.domain t) ⟶ N)
  coord : ∀ t ht (x : timeCoordinate.domain t), timeCoordinate.coord ((translateOnOverlap t ht).base x) =
    timeCoordinate.translate t x.val
  comp : ∀ {s t : ℝ} (hs : |s| < ε) (ht : |t| < ε) (hst : |s+t| < ε)
    {Y : sources.XManifold} (a : Y ⟶ part N (timeCoordinate.domain s))
    (b : Y ⟶ part N (timeCoordinate.domain t)) (e : Y ⟶ part N (timeCoordinate.domain (s+t))),
    a ≫ translateOnOverlap s hs = b ≫ enter N (timeCoordinate.domain t) →
    a ≫ enter N (timeCoordinate.domain s) = e ≫ enter N (timeCoordinate.domain (s+t)) →
    b ≫ translateOnOverlap t ht = e ≫ translateOnOverlap (s+t) hst

namespace ShortTimeTranslations

variable {ε : ℝ} (d : ShortTimeTranslations (sources := sources) N timeCoordinate ε)

def Narrow {N : sources.XManifold} (timeCoordinate : N.base.TimeCoordinate SpatialFactor) (ε : ℝ) : Prop :=
  ∀ x, |(timeCoordinate.coord x).1| < ε / 2

theorem Narrow.bound (h : Narrow (N := N) timeCoordinate ε) {t : ℝ} (x : timeCoordinate.domain t) : |t| < ε := by
  obtain ⟨y,hy⟩ := x.property
  have k : (timeCoordinate.coord y).1 = t + (timeCoordinate.coord x.val).1 := congrArg Prod.fst hy
  have a := abs_lt.mp (h x.val)
  have b := abs_lt.mp (h y)
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

variable (h : Narrow (N := N) timeCoordinate ε)

open Classical in
def extendTranslation (h : Narrow (N := N) timeCoordinate ε) (t : ℝ) : part N (timeCoordinate.domain t) ⟶ N :=
  if ht : |t| < ε then d.translateOnOverlap t ht else
    (initialOfEmpty (part N (timeCoordinate.domain t)) ⟨fun x => ht (h.bound x)⟩).to N

theorem extendTranslation_eq (t : ℝ) (ht : |t| < ε) : d.extendTranslation h t = d.translateOnOverlap t ht :=
  by simp [extendTranslation,ht]

def extend (h : Narrow (N := N) timeCoordinate ε) : LocalTimeTranslations (sources :=
    sources) N timeCoordinate where
  translateOnOverlap := d.extendTranslation h
  coord t x := by
    rw [d.extendTranslation_eq h t (h.bound x)]
    exact d.coord _ _ _
  comp {s t Y} a b e := by
    rcases isEmpty_or_nonempty Y.base.space with he | hn
    · exact fun _ _ => (initialOfEmpty Y he).hom_ext _ _
    obtain ⟨x⟩ := hn
    have hs := h.bound (a.base x)
    have ht := h.bound (b.base x)
    have hst := h.bound (e.base x)
    rw [d.extendTranslation_eq h _ hs,d.extendTranslation_eq h _ ht,d.extendTranslation_eq h _ hst]
    exact d.comp hs ht hst a b e

theorem extend_unique (translations : LocalTimeTranslations (sources := sources) N timeCoordinate)
    (he : ∀ t ht, translations.translateOnOverlap t = d.translateOnOverlap t ht) : translations =
      d.extend h := by
  have k : translations.translateOnOverlap = d.extendTranslation h := by
    funext t
    by_cases ht : |t| < ε
    · exact (he t ht).trans (d.extendTranslation_eq h t ht).symm
    · exact (initialOfEmpty (part N (timeCoordinate.domain t)) ⟨fun x => ht (h.bound x)⟩).hom_ext _ _
  cases translations with
  | mk translateOnOverlap coord comp =>
    change translateOnOverlap = d.extendTranslation h at k
    subst translateOnOverlap
    rfl

end ShortTimeTranslations
end Wormholes.Source.SmoothStack
