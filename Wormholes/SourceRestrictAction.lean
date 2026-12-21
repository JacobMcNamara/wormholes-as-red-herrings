module

public import Wormholes.SourceSmallAction

/-!
# Restricting a local time symmetry

Restriction to any smaller coordinate neighborhood gives the same
𝓧-preserving translation there. On a sufficiently thin collar, the translations
defined for small parameters give the required local action.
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


namespace ShortTimeTranslations

variable {N' : sources.XManifold} {c' : N'.base.TimeCoordinate SpatialFactor} (i : N' ⟶ N)
  (hi : Function.Injective i.base.toFun)
  (hc : ∀ x, timeCoordinate.coord (i.base x) = c'.coord x) {ε : ℝ}
  (d : ShortTimeTranslations (sources := sources) N timeCoordinate ε)

theorem translate (x : N'.base.space) (t : ℝ)
    (hc : ∀ y, timeCoordinate.coord (i.base y) = c'.coord y) :
    timeCoordinate.translate t (i.base x) = c'.translate t x := by
  simp only [Spacetime.TimeCoordinate.translate,hc]

include hc in
theorem leg_exists (t : ℝ) : ∃ a : part N' (c'.domain t) ⟶ part N (timeCoordinate.domain t),
    a ≫ enter N (timeCoordinate.domain t) = enter N' (c'.domain t) ≫ i := by
  let f := enter N' (c'.domain t) ≫ i
  have mem : ∀ x, f.base x ∈ timeCoordinate.domain t := by
    intro x
    obtain ⟨y,hy⟩ := x.property
    exact ⟨i.base y,(hc y).trans (hy.trans (translate i x.val t hc).symm)⟩
  obtain ⟨a,⟨_,ha⟩,_⟩ := factor_base f (enter N (timeCoordinate.domain t))
    (Spacetime.openLiftTo _ f.base mem) rfl
  exact ⟨a,ha⟩

def leg (hc : ∀ x, timeCoordinate.coord (i.base x) = c'.coord x) (t : ℝ) :
    part N' (c'.domain t) ⟶ part N (timeCoordinate.domain t) :=
  (leg_exists i hc t).choose

@[reassoc] theorem leg_enter (hc : ∀ x, timeCoordinate.coord (i.base x) = c'.coord x) (t : ℝ) :
    leg i hc t ≫ enter N (timeCoordinate.domain t) = enter N' (c'.domain t) ≫ i :=
  (leg_exists i hc t).choose_spec

include hi in
theorem restrict_exists (hc : ∀ x, timeCoordinate.coord (i.base x) = c'.coord x) (t : ℝ) (ht : |t| < ε) :
    ∃ f : part N' (c'.domain t) ⟶ N', f ≫ i = leg i hc t ≫ d.translateOnOverlap t ht := by
  let b := leg i hc t ≫ d.translateOnOverlap t ht
  have mem : ∀ x, b.base x ∈ Set.range i.base.toFun := by
    intro x
    obtain ⟨y,hy⟩ := x.property
    refine ⟨y,timeCoordinate.embedding.injective ?_⟩
    have e := congrArg (fun a : part N' (c'.domain t) ⟶ N => a.base x) (leg_enter i hc t)
    change ((leg i hc t).base x).val = i.base x.val at e
    exact (hc y).trans (hy.trans ((translate i _ t hc).symm.trans
      ((congrArg (timeCoordinate.translate t) e.symm).trans (d.coord t ht _).symm)))
  obtain ⟨l,hl⟩ := Spacetime.lift_of_range i.base hi b.base mem
  obtain ⟨a,⟨_,ha⟩,_⟩ := factor_base b i l hl
  exact ⟨a,ha⟩

def restrictTranslation (hi : Function.Injective i.base.toFun)
    (hc : ∀ x, timeCoordinate.coord (i.base x) = c'.coord x) (t : ℝ) (ht : |t| < ε) :
    part N' (c'.domain t) ⟶ N' :=
  (d.restrict_exists i hi hc t ht).choose

theorem restrictTranslation_spec (hi : Function.Injective i.base.toFun)
    (hc : ∀ x, timeCoordinate.coord (i.base x) = c'.coord x) (t : ℝ) (ht : |t| < ε) :
    d.restrictTranslation i hi hc t ht ≫ i = leg i hc t ≫ d.translateOnOverlap t ht :=
  (d.restrict_exists i hi hc t ht).choose_spec

def restrict (hi : Function.Injective i.base.toFun)
    (hc : ∀ x, timeCoordinate.coord (i.base x) = c'.coord x) :
    ShortTimeTranslations (sources := sources) N' c' ε where
  translateOnOverlap := d.restrictTranslation i hi hc
  coord t ht x := by
    have k := congrArg (fun a : part N' (c'.domain t) ⟶ N => a.base x)
      (d.restrictTranslation_spec i hi hc t ht)
    have e := congrArg (fun a : part N' (c'.domain t) ⟶ N => a.base x) (leg_enter i hc t)
    change ((leg i hc t).base x).val = i.base x.val at e
    exact (hc _).symm.trans ((congrArg timeCoordinate.coord k).trans ((d.coord _ _ _).trans
      ((congrArg (timeCoordinate.translate t) e).trans (translate i _ t hc))))
  comp {s t} hs ht hst Y a b g h k := by
    let _ := Spacetime.mono_of_injective i.base hi
    let _ := mono_of_base i
    apply (cancel_mono i).mp
    rw [Category.assoc,Category.assoc,d.restrictTranslation_spec,d.restrictTranslation_spec,
      ← Category.assoc,← Category.assoc]
    apply d.comp hs ht hst (a ≫ leg i hc s)
    · rw [Category.assoc,Category.assoc,leg_enter,← d.restrictTranslation_spec i hi hc,
        ← Category.assoc,← Category.assoc,h]
    · rw [Category.assoc,Category.assoc,leg_enter,leg_enter,
        ← Category.assoc,← Category.assoc,k]

end ShortTimeTranslations
end Wormholes.Source.SmoothStack
