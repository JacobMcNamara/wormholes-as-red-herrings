module

public import Wormholes.SourceTimeLiftsLaws
public import Wormholes.SourceTimeBand

/-!
# Small steps determine local translation on a narrow band

On a nonempty test object the two endpoints bound the time difference.
For an empty test object descent makes the lift unique at any time.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack

open CategoryTheory Opposite TopologicalSpace Wormholes.Spatial.Germ

universe u v h v' u'
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel}

universe b
variable {SpatialFactor : Type b} [TopologicalSpace SpatialFactor] {M : Spacetime.{u} smoothModel}
  {c : M.ProductTimeCoordinate SpatialFactor} {N : sources.XManifold} {i : N.base ⟶ M}

open GermRep

namespace TimeTranslationLifts
variable {ε : ℝ} {hi : Function.Injective i.toFun}
  (translationLifts : TimeTranslationLifts (sources := sources) c N i hi ε) {Y : sources.XManifold}

variable {r : ℝ}
local notation "B" => part N (c.band i r)
local notation "j" => enter N (c.band i r)

theorem empty_ext {Z : sources.XManifold} [IsEmpty Y.base.space] (f g : Y ⟶ Z) : f = g := by
  have h : (⊥ : Sieve Y.base) ∈ Spacetime.site smoothModel Y.base :=
    (Spacetime.mem_site_iff _).mpr (fun x => isEmptyElim x)
  have p : Limits.IsInitial Y.base := Limits.IsInitial.ofUniqueHom
    (fun _ => ⟨isEmptyElim,fun x => isEmptyElim x⟩)
    (fun _ _ => Spacetime.hom_ext fun x => isEmptyElim x)
  exact (totalInitialOfBot sources.value Y h p).hom_ext f g

def TranslatesOnBand (t : ℝ) (f g : Y ⟶ B) : Prop :=
  Nonempty Y.base.space → ∃ ht : |t| < ε, translationLifts.Related t ht (f ≫ j) (g ≫ j)

theorem band_base {t : ℝ} {f g : Y ⟶ B} (p : translationLifts.TranslatesOnBand t f g) :
    f.base ≫ ((j).base ≫ i) ≫ c.timeTranslation t = g.base ≫ (j).base ≫ i := by
  cases isEmpty_or_nonempty Y.base.space with
  | inl h => exact Spacetime.hom_ext fun x => isEmptyElim x
  | inr h =>
    obtain ⟨_,k⟩ := p h
    exact translationLifts.related_base k

theorem band_lift (hε : r + r ≤ ε) (t : ℝ) (f : Y ⟶ B) (q : Y.base ⟶ (B).base)
    (p : f.base ≫ ((j).base ≫ i) ≫ c.timeTranslation t = q ≫ (j).base ≫ i) :
    ∃! g : Y ⟶ B, g.base = q ∧ translationLifts.TranslatesOnBand t f g := by
  cases isEmpty_or_nonempty Y.base.space with
  | inl h =>
    exact ⟨f,⟨Spacetime.hom_ext fun x => isEmptyElim x,fun h' => isEmptyElim h'.some⟩,
      fun _ _ => empty_ext _ _⟩
  | inr h =>
    have ht := (c.small_translation i r t f.base q p).trans_le hε
    obtain ⟨b,⟨hb,e⟩,ub⟩ := translationLifts.exists_related t ht (f ≫ j) (q ≫ (j).base) p
    obtain ⟨g,⟨hg,k⟩,ug⟩ := factor_base b j q hb.symm
    refine ⟨g,⟨hg,fun _ => ⟨ht,?_⟩⟩,?_⟩
    · rw [k]
      exact e
    · rintro w ⟨hw,ew⟩
      obtain ⟨_,u⟩ := ew h
      exact ug w ⟨hw,ub (w ≫ j) ⟨congrArg (fun l => l ≫ (j).base) hw,u⟩⟩

def translationsOnBand (hr : 0 < r) (hε : r + r ≤ ε) : TranslationRelation (sources := sources) c B ((j).base ≫
    i) where
  Translates t f g := translationLifts.TranslatesOnBand t f g
  base p := translationLifts.band_base p
  lift t f q p := translationLifts.band_lift hε t f q p
  zero f := fun _ => ⟨by rw [abs_zero]; exact (add_pos hr hr).trans_le hε,
    translationLifts.zero ((add_pos hr hr).trans_le hε) _⟩
  add := by
    intro Z s t f g z p q h
    obtain ⟨_,e⟩ := p h
    obtain ⟨_,k⟩ := q h
    have ht := (c.small_translation i r (s+t) f.base z.base (translationLifts.add_base e k)).trans_le hε
    exact ⟨ht,translationLifts.add ht e k⟩
  pre := by
    intro Z X t f g p a h
    obtain ⟨ht,e⟩ := p ⟨a.base h.some⟩
    refine ⟨ht,?_⟩
    rw [Category.assoc,Category.assoc]
    exact translationLifts.pre e a

end TimeTranslationLifts
end Wormholes.Source.SmoothStack
