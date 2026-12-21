module

public import Wormholes.SourceTimeLiftsIso

/-!
# Unit and inverse laws from the composition of small steps
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack

open CategoryTheory Opposite TopologicalSpace Wormholes.Spatial.Germ

universe u v h v' u'
variable {descentLevel : DescentLevel}
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel descentLevel}

universe b
variable {SpatialFactor : Type b} [TopologicalSpace SpatialFactor] {M : Spacetime.{u} smoothModel}
  {c : M.ProductTimeCoordinate SpatialFactor} {N : sources.XManifold} {i : N.base ⟶ M}

open GermRep

namespace TimeTranslationLifts
variable {ε : ℝ} {hi : Function.Injective i.toFun}
  (translationLifts : TimeTranslationLifts (sources := sources) c N i hi ε) {Y : sources.XManifold}

theorem unique {t : ℝ} {ht : |t| < ε} {a b z : Y ⟶ N} (h : translationLifts.Related t ht a b)
    (k : translationLifts.Related t ht a z) : b = z := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := k
  rw [(cancel_mono (enter N _)).mp (hu.trans hv.symm)]

theorem left_unique {t : ℝ} {ht : |t| < ε} {a b z : Y ⟶ N} (h : translationLifts.Related t ht b a)
    (k : translationLifts.Related t ht z a) : b = z := by
  obtain ⟨u,rfl,hu⟩ := h
  obtain ⟨v,rfl,hv⟩ := k
  rw [(cancel_mono (translationLifts.translateOnOverlap t ht)).mp (hu.trans hv.symm)]

theorem add_base {s t : ℝ} {hs : |s| < ε} {ht : |t| < ε} {a b z : Y ⟶ N}
    (h : translationLifts.Related s hs a b) (k : translationLifts.Related t ht b z) :
    a.base ≫ i ≫ c.timeTranslation (s+t) = z.base ≫ i := by
  rw [add_comm s t,← c.comp,← Category.assoc i,← Category.assoc a.base,
    translationLifts.related_base h,Category.assoc,translationLifts.related_base k]

theorem add {s t : ℝ} {hs : |s| < ε} {ht : |t| < ε} (hst : |s+t| < ε)
    {a b z : Y ⟶ N} (h : translationLifts.Related s hs a b) (k : translationLifts.Related t ht b z) :
    translationLifts.Related (s+t) hst a z := by
  obtain ⟨_,⟨_,w,hw,_⟩,_⟩ := translationLifts.exists_related (s+t) hst a z.base (translationLifts.add_base h k)
  obtain ⟨u,hu,hu'⟩ := h
  obtain ⟨v,hv,hv'⟩ := k
  exact ⟨w,hw,(translationLifts.comp hs ht hst u v w (hu'.trans hv.symm) (hu.trans hw.symm)).symm.trans hv'⟩

theorem transport {s t : ℝ} {hs : |s| < ε} (ht : |t| < ε) (p : s = t)
    {a b : Y ⟶ N} (h : translationLifts.Related s hs a b) : translationLifts.Related t ht a b := by
  subst t
  exact h

theorem zero (he : 0 < ε) (a : Y ⟶ N) : translationLifts.Related 0 (by rwa [abs_zero]) a a := by
  have h : |(0 : ℝ)| < ε := by rwa [abs_zero]
  obtain ⟨b,⟨hb,p⟩,_⟩ := translationLifts.exists_related 0 h a a.base (by rw [c.zero,Category.comp_id])
  obtain ⟨z,⟨_,k⟩,_⟩ := translationLifts.exists_related 0 h b b.base (by rw [c.zero,Category.comp_id])
  have e := translationLifts.add (by rwa [zero_add] : |(0:ℝ)+0| < ε) p k
  have eb := translationLifts.unique p (translationLifts.transport h (zero_add 0) e)
  subst z
  have ea := translationLifts.left_unique p k
  subst b
  exact p

theorem reverse {t : ℝ} {ht : |t| < ε} {a b : Y ⟶ N} (h : translationLifts.Related t ht a b) :
    translationLifts.Related (-t) (by rwa [abs_neg]) b a := by
  have he := lt_of_le_of_lt (abs_nonneg _) ht
  have e : b.base ≫ i ≫ c.timeTranslation (-t) = a.base ≫ i := by
    rw [← Category.assoc,← translationLifts.related_base h,Category.assoc,Category.assoc,
      c.comp,neg_add_cancel,c.zero,Category.comp_id]
  obtain ⟨z,⟨_,k⟩,_⟩ := translationLifts.exists_related (-t) (by rwa [abs_neg]) b a.base e
  have p := translationLifts.add (by rwa [add_neg_cancel,abs_zero] : |t+ -t| < ε) h k
  have ez := translationLifts.unique (translationLifts.transport (by rwa [abs_zero]) (add_neg_cancel t) p)
    (translationLifts.zero he a)
  subst z
  exact k

theorem translateOnOverlap_related (t : ℝ) (ht : |t| < ε) :
    translationLifts.Related t ht (enter N (c.domain i t)) (translationLifts.translateOnOverlap t ht) :=
  ⟨𝟙 _,Category.id_comp _,Category.id_comp _⟩

@[reassoc] theorem domainIso_hom_translateOnOverlap (t : ℝ) (ht : |t| < ε) :
    (translationLifts.domainIso t ht).hom ≫ translationLifts.translateOnOverlap (-t) (by rwa [abs_neg]) = enter N (c.domain i t) :=
  translationLifts.unique ⟨_,translationLifts.domainIso_hom_incl t ht,rfl⟩ (translationLifts.reverse
    (translationLifts.translateOnOverlap_related t ht))

theorem translateOnOverlap_zero (he : 0 < ε) :
    translationLifts.translateOnOverlap 0 (by rwa [abs_zero]) = enter N (c.domain i 0) :=
  translationLifts.unique (translationLifts.translateOnOverlap_related 0 _) (translationLifts.zero he _)

end TimeTranslationLifts
end Wormholes.Source.SmoothStack
