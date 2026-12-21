module

public import Wormholes.SourceTimeLifts

/-!
# A single triangle for each pair of small time steps

The common domain consists of starting points whose translates by
both s and s+t lie in the patch. The 𝓧-preserving local diffeomorphism to the domain of
the second step is fixed by its initial point. Every compatible triple
of test maps therefore factors uniquely through this common domain.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.TimeTranslationLifts

open CategoryTheory TopologicalSpace Wormholes.Spatial.Germ GermRep

universe u v h v' u' b
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel} {SpatialFactor : Type b} [TopologicalSpace SpatialFactor]
  {M : Spacetime.{u} smoothModel} {c : M.ProductTimeCoordinate SpatialFactor} {N : sources.XManifold}
    {i : N.base ⟶ M}

section
variable (c N i) (s t : ℝ)

abbrev triangleDomain : Opens N.base.space := c.domain i s ⊓ c.domain i (s+t)

def firstLeg : part N (triangleDomain c N i s t) ⟶ part N (c.domain i s) :=
  withinOpen N inf_le_left

def lastLeg : part N (triangleDomain c N i s t) ⟶ part N (c.domain i (s+t)) :=
  withinOpen N inf_le_right

@[reassoc] theorem firstLeg_enter :
    firstLeg c N i s t ≫ enter N (c.domain i s) = enter N (triangleDomain c N i s t) :=
  withinOpen_enter _

@[reassoc] theorem lastLeg_enter :
    lastLeg c N i s t ≫ enter N (c.domain i (s+t)) = enter N (triangleDomain c N i s t) :=
  withinOpen_enter _

end

variable {hi : Function.Injective i.toFun} {ε s t : ℝ}
  (f : ∀ t : ℝ, |t| < ε → (part N (c.domain i t) ⟶ N))
  (base : ∀ t ht, (f t ht).base = c.translateOnOverlap i hi t)
  {Y : sources.XManifold}

include base in
private theorem translateOnOverlap_pre_base (hs : |s| < ε) (a : Y ⟶ part N (c.domain i s)) :
    (a ≫ f s hs).base ≫ i = (a ≫ enter N (c.domain i s)).base ≫ i ≫ c.timeTranslation s := by
  change (a.base ≫ (f s hs).base) ≫ i = (a.base ≫ N.base.incl _) ≫ i ≫ c.timeTranslation s
  erw [base, Category.assoc, c.translateOnOverlap_base, Category.assoc]
  rfl

include base in
theorem middle_exists (hs : |s| < ε) (hst : |s+t| < ε) :
    ∃! b : part N (triangleDomain c N i s t) ⟶ part N (c.domain i t),
      b ≫ enter N (c.domain i t) = firstLeg c N i s t ≫ f s hs := by
  have e : (firstLeg c N i s t ≫ f s hs).base ≫ i ≫ c.timeTranslation t =
      (lastLeg c N i s t ≫ f (s+t) hst).base ≫ i := by
    rw [← Category.assoc, translateOnOverlap_pre_base f base, translateOnOverlap_pre_base f base, firstLeg_enter,
      lastLeg_enter, Category.assoc, Category.assoc, c.comp, add_comm t s]
  obtain ⟨l,hl,_⟩ := c.factor i hi t _ _ e
  obtain ⟨b,⟨_,hb⟩,_⟩ := factor_base (firstLeg c N i s t ≫ f s hs) (enter N (c.domain i t)) l hl
  exact ⟨b,hb,fun _ h => (cancel_mono (enter N _)).mp (h.trans hb.symm)⟩

def middleLeg (hs : |s| < ε) (hst : |s+t| < ε) :
    part N (triangleDomain c N i s t) ⟶ part N (c.domain i t) :=
  (middle_exists f base hs hst).choose

@[reassoc] theorem middleLeg_enter (hs : |s| < ε) (hst : |s+t| < ε) :
    middleLeg f base hs hst ≫ enter N (c.domain i t) = firstLeg c N i s t ≫ f s hs :=
  (middle_exists f base hs hst).choose_spec.1

theorem triangle_factor (hs : |s| < ε) (hst : |s+t| < ε)
    (a : Y ⟶ part N (c.domain i s)) (b : Y ⟶ part N (c.domain i t))
    (e : Y ⟶ part N (c.domain i (s+t)))
    (hab : a ≫ f s hs = b ≫ enter N (c.domain i t))
    (hae : a ≫ enter N (c.domain i s) = e ≫ enter N (c.domain i (s+t))) :
    ∃! u : Y ⟶ part N (triangleDomain c N i s t),
      u ≫ firstLeg c N i s t = a ∧ u ≫ middleLeg f base hs hst = b ∧ u ≫ lastLeg c N i s t = e := by
  let W := triangleDomain c N i s t
  let p := a ≫ enter N (c.domain i s)
  have hw (y : Y.base.space) : p.base y ∈ W := by
    refine ⟨(a.base y).property,?_⟩
    unfold p
    rw [hae]
    exact (e.base y).property
  let l := Spacetime.openLiftTo W p.base hw
  obtain ⟨u,⟨_,hu⟩,_⟩ := factor_base p (enter N W) l rfl
  have ua : u ≫ firstLeg c N i s t = a := by
    apply (cancel_mono (enter N _)).mp
    rw [Category.assoc,firstLeg_enter]
    exact hu
  refine ⟨u,⟨ua,?_,?_⟩,?_⟩
  · apply (cancel_mono (enter N _)).mp
    rw [Category.assoc,middleLeg_enter,← Category.assoc,ua,hab]
  · apply (cancel_mono (enter N _)).mp
    rw [Category.assoc,lastLeg_enter]
    exact hu.trans hae
  · intro v hv
    apply (cancel_mono (enter N W)).mp
    rw [← firstLeg_enter c N i s t,← Category.assoc,← Category.assoc,hv.1,ua]

def ofTriangles (law : ∀ {s t : ℝ} (hs : |s| < ε) (ht : |t| < ε) (hst : |s+t| < ε),
    middleLeg f base hs hst ≫ f t ht = lastLeg c N i s t ≫ f (s+t) hst) :
    TimeTranslationLifts (sources := sources) c N i hi ε where
  translateOnOverlap := f
  base := base
  comp := by
    intro s t hs ht hst Y a b e hab hae
    obtain ⟨u,⟨_,hb,he⟩,_⟩ := triangle_factor f base hs hst a b e hab hae
    rw [← hb,← he,Category.assoc,Category.assoc,law hs ht hst]

theorem triangle (translationLifts : TimeTranslationLifts (sources := sources) c N i hi ε)
    (hs : |s| < ε) (ht : |t| < ε) (hst : |s+t| < ε) :
    middleLeg translationLifts.translateOnOverlap translationLifts.base hs hst ≫
      translationLifts.translateOnOverlap t ht = lastLeg c N i s t ≫ translationLifts.translateOnOverlap
      (s+t) hst :=
  translationLifts.comp hs ht hst (firstLeg c N i s t) _ _ (middleLeg_enter translationLifts.translateOnOverlap
    translationLifts.base hs hst).symm
    ((firstLeg_enter c N i s t).trans (lastLeg_enter c N i s t).symm)

end Wormholes.Source.SmoothStack.TimeTranslationLifts
