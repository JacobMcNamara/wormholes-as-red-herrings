module

public import Wormholes.SourceTraceComponentsDeck
public import Wormholes.SourceGermClosure
public import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# The space underlying the mapping torus is (ℝ/tℤ) × P

A vertical 𝓧-automorphism may act on the 𝓧-structure. Its point map is
the identity, so the underlying self-gluing identifies precisely the
two copies of each spatial point at the ends of the interval.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory Set Topology

universe u v h v' u' b
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel}
  {SpatialFactor : Type b} [TopologicalSpace SpatialFactor]

local notation "germOf" => Functor.obj (germs sources)

namespace TimeTranslationsOnProduct

variable (translations : TimeTranslationsOnProduct sources SpatialFactor) {t : ℝ}

def zeroSliceHomeomorph : translations.zeroSlice.carrier ≃ₜ SpatialFactor := by
  let i (p : SpatialFactor) : translations.zeroSlice.carrier := ⟨translations.coordinates.symm (0,p),by
    change (translations.coordinates (translations.coordinates.symm (0,p))).1 = 0
    rw [translations.coordinates.apply_symm_apply]⟩
  refine ⟨⟨fun x => (translations.coordinates x.val).2, i, ?_, ?_⟩,
    translations.coordinates.continuous.snd.comp continuous_subtype_val, ?_⟩
  · intro x
    apply Subtype.ext
    apply translations.coordinates.injective
    change translations.coordinates (translations.coordinates.symm (0,(translations.coordinates x.val).2)) =
      translations.coordinates x.val
    rw [translations.coordinates.apply_symm_apply]
    exact Prod.ext (show (translations.coordinates x.val).1 = 0 from x.property).symm rfl
  · intro p
    exact congrArg Prod.snd (translations.coordinates.apply_symm_apply (0,p))
  · exact (translations.coordinates.symm.continuous.comp
      (continuous_const.prodMk continuous_id)).subtype_mk _

/-- Reduce the time coordinate modulo t, keeping the spatial point fixed. -/
def timeMod (t : ℝ) (x : translations.ambient.base.space) : AddCircle t × SpatialFactor :=
  (↑(translations.coordinates x).1, (translations.coordinates x).2)

theorem continuous_timeMod (t : ℝ) : Continuous (translations.timeMod t) :=
  ((AddCircle.continuous_mk' t).comp translations.coordinates.continuous.fst).prodMk
    translations.coordinates.continuous.snd

theorem timeMod_cylinderRegion_surjective (ht : 0 < t) :
    Function.Surjective (fun x : (translations.cylinderRegion t).carrier => translations.timeMod t x.val) := by
  let _ : Fact (0 < t) := ⟨ht⟩
  rintro ⟨z,p⟩
  obtain ⟨s,hs,rfl⟩ := AddCircle.eq_coe_Ico z
  have h : translations.coordinates.symm (s,p) ∈ (translations.cylinderRegion t).carrier := by
    change (translations.coordinates (translations.coordinates.symm (s,p))).1 ∈ Icc 0 t
    rw [translations.coordinates.apply_symm_apply]
    exact Ico_subset_Icc_self hs
  refine ⟨⟨_,h⟩,?_⟩
  simp only [timeMod, Homeomorph.apply_symm_apply]

variable {translations}

private theorem timeMod_fibers {x y : ℝ} (ht : 0 < t)
    (hx : x ∈ Icc 0 t) (hy : y ∈ Icc 0 t) (h : (x : AddCircle t) = ↑y) :
    x = y ∨ x = t ∧ y = 0 ∨ y = t ∧ x = 0 := by
  let _ : Fact (0 < t) := ⟨ht⟩
  rcases hx.2.eq_or_lt with rfl|hx'
  · rcases hy.2.eq_or_lt with h'|hy'
    · exact Or.inl h'.symm
    · exact Or.inr (Or.inl ⟨rfl, (AddCircle.coe_eq_zero_iff_of_mem_Ico
        ⟨hy.1,hy'⟩).mp (h.symm.trans (AddCircle.coe_period _))⟩)
  rcases hy.2.eq_or_lt with rfl|hy'
  · exact Or.inr (Or.inr ⟨rfl, (AddCircle.coe_eq_zero_iff_of_mem_Ico
      ⟨hx.1,hx'⟩).mp (h.trans (AddCircle.coe_period _))⟩)
  exact Or.inl (AddCircle.injOn_coe_Ico t 0 ⟨hx.1,by simpa using hx'⟩
    ⟨hy.1,by simpa using hy'⟩ h)

namespace VerticalAut

variable (a : translations.VerticalAut)

theorem timeMod_deck (t : ℝ) (x : translations.ambient.base.space) :
    translations.timeMod t ((a.deck t).hom.base x) = translations.timeMod t x := by
  simp only [timeMod, a.deck_coord, AddCircle.coe_add, AddCircle.coe_period, zero_add]

private theorem pair {t : ℝ} (ht : 0 < t) {x y : (translations.cylinderRegion t).carrier}
    (hx : (translations.coordinates x.val).1 = t) (hy : (translations.coordinates y.val).1 = 0)
    (e : (translations.coordinates x.val).2 = (translations.coordinates y.val).2) :
    ∃ z, point ((germs sources).map (a.deckInclusion ht)) z = x ∧ point (translations.start ht) z = y := by
  refine ⟨⟨y.val,hy⟩, Subtype.ext ?_, Subtype.ext (point_map_val _ _)⟩
  rw [point_map_val, a.deckInclusion_arrow]
  apply translations.coordinates.injective
  rw [a.deck_coord]
  exact Prod.ext (by change t + (translations.coordinates y.val).1 = _; rw [hx,hy,add_zero]) e.symm

theorem timeMod_eq_iff_endpoints (ht : 0 < t) (x y : (translations.cylinderRegion t).carrier) :
    translations.timeMod t x.val = translations.timeMod t y.val ↔
      x = y ∨
        (∃ z, point ((germs sources).map (a.deckInclusion ht)) z = x ∧ point (translations.start ht) z = y) ∨
        (∃ z, point ((germs sources).map (a.deckInclusion ht)) z = y ∧ point (translations.start ht) z = x) := by
  symm
  have pair (z : translations.zeroSlice.carrier) :
      translations.timeMod t (point ((germs sources).map (a.deckInclusion ht)) z).val =
        translations.timeMod t (point (translations.start ht) z).val := by
    rw [TimeTranslationsOnProduct.start, point_map_val, point_map_val, a.deckInclusion_arrow]
    exact a.timeMod_deck t z.val
  constructor
  · rintro (rfl|⟨z,rfl,rfl⟩|⟨z,rfl,rfl⟩)
    · rfl
    · exact pair z
    · exact (pair z).symm
  · intro e
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj e
    rcases TimeTranslationsOnProduct.timeMod_fibers ht x.property y.property h₁ with hxy|⟨hx,hy⟩|⟨hy,hx⟩
    · exact Or.inl (Subtype.ext (translations.coordinates.injective (Prod.ext hxy h₂)))
    · exact Or.inr (Or.inl (a.pair ht hx hy h₂))
    · exact Or.inr (Or.inr (a.pair ht hy hx h₂.symm))

end VerticalAut
end TimeTranslationsOnProduct

namespace SelfGluingCoequalizer

variable {translations : TimeTranslationsOnProduct sources SpatialFactor} {a : translations.VerticalAut}
  {t : ℝ} {ht : 0 < t}
  {T : sources.GermRep} {m : (germs sources).obj (translations.cylinderRegion t) ⟶ (germs sources).obj T}
  (h : SelfGluingCoequalizer ((germs sources).map (a.deckInclusion ht)) (translations.start ht) m)
include h

theorem point_eq_iff_timeMod (x y : (translations.cylinderRegion t).carrier) :
    point m x = point m y ↔ translations.timeMod t x.val = translations.timeMod t y.val := by
  exact (h.point_eq_iff x y).trans (a.timeMod_eq_iff_endpoints ht x y).symm

/-- The identification respects the given map on the entire fundamental domain. -/
theorem exists_circle_prod_homeomorph [CompactSpace SpatialFactor] :
    ∃ e : T.carrier ≃ₜ AddCircle t × SpatialFactor,
      ∀ x : (translations.cylinderRegion t).carrier, e (point m x) = translations.timeMod t x.val := by
  let _ : CompactSpace (translations.cylinderRegion t).carrier := isCompact_iff_compactSpace.mp
    (translations.compact_cylinderRegion t)
  let _ : CompactSpace T.carrier := h.onto.compactSpace (point_continuous m)
  let _ : T2Space SpatialFactor := translations.zeroSliceHomeomorph.symm.isEmbedding.t2Space
  let q := fun z => translations.timeMod t (Function.surjInv h.onto z).val
  have hq (x : (translations.cylinderRegion t).carrier) : q (point m x) = translations.timeMod t x.val :=
    (h.point_eq_iff_timeMod _ _).mp (Function.surjInv_eq _ _)
  have hcont : Continuous q := by
    rw [(IsQuotientMap.of_surjective_continuous h.onto (point_continuous m)).continuous_iff,
      show q ∘ point m = _ from funext hq]
    exact (translations.continuous_timeMod t).comp continuous_subtype_val
  have hq' : IsHomeomorph q := by
    refine isHomeomorph_iff_continuous_bijective.mpr ⟨hcont,?_,?_⟩
    · intro x y
      obtain ⟨x,rfl⟩ := h.onto x
      obtain ⟨y,rfl⟩ := h.onto y
      rw [hq,hq]
      exact (h.point_eq_iff_timeMod _ _).mpr
    · intro z
      obtain ⟨x,rfl⟩ := translations.timeMod_cylinderRegion_surjective ht z
      exact ⟨point m x, hq x⟩
  exact ⟨hq'.homeomorph q,hq⟩

end SelfGluingCoequalizer

variable {X S T Y : sources.GermRep} {f g : (germs sources).obj S ⟶ (germs sources).obj X}

/-- Transport the coequalizer with its pointwise description to any
isomorphic target in the germ category. -/
theorem SelfGluingCoequalizer.post_iso {m : germOf X ⟶ germOf T} (h : SelfGluingCoequalizer f g m)
    (e : germOf T ≅ germOf Y) :
    SelfGluingCoequalizer f g (m ≫ e.hom) := by
  refine ⟨by rw [← Category.assoc,h.agree,Category.assoc],?_,?_,?_⟩
  · intro R z hz
    obtain ⟨w,hw,hu⟩ := h.universal z hz
    refine ⟨e.inv ≫ w, by dsimp only; rw [Category.assoc, e.hom_inv_id_assoc, hw], ?_⟩
    intro u he
    rw [Category.assoc] at he
    rw [← hu (e.hom ≫ u) he, e.inv_hom_id_assoc]
  · intro y
    obtain ⟨x,hx⟩ := h.onto (point e.inv y)
    exact ⟨x, by rw [point_comp,hx,← point_comp,e.inv_hom_id,point_id]⟩
  · intro x y hxy
    rw [point_comp,point_comp] at hxy
    exact h.fibers _ _ ((homeomorph e).injective hxy)

/-- Express the quotient directly on a representative of the closed 𝓧-manifold. -/
theorem ClosureClass.exists_full {closedClass : sources.ClosedIsoClass} (h : ClosureClass f g closedClass) :
    ∃ (b : sources.ClosedXManifold) (m : germOf X ⟶ germOf ((wholeManifold sources).obj (sources.underlying b))),
      SelfGluingCoequalizer f g m ∧ sources.classOf b.1 b.2 = closedClass := by
  obtain ⟨T,m,hm,b,⟨e⟩,hd⟩ := h
  exact ⟨b,_,hm.post_iso (Y := (wholeManifold sources).obj (sources.underlying b)) e,hd⟩

theorem ClosureClass.exists_circle_prod [CompactSpace SpatialFactor] {translations :
    TimeTranslationsOnProduct sources SpatialFactor} {a : translations.VerticalAut}
    {t : ℝ} {ht : 0 < t} {closedClass : sources.ClosedIsoClass}
    (h : ClosureClass ((germs sources).map (a.deckInclusion ht)) (translations.start ht) closedClass) :
    ∃ (b : sources.ClosedXManifold)
      (m : germOf (translations.cylinderRegion t) ⟶ germOf ((wholeManifold sources).obj (sources.underlying b)))
      (e : (sources.underlying b).base.space ≃ₜ AddCircle t × SpatialFactor),
      SelfGluingCoequalizer ((germs sources).map (a.deckInclusion ht)) (translations.start ht) m ∧
      (∀ x, e (point m x).val = translations.timeMod t x.val) ∧ sources.classOf b.1 b.2 = closedClass := by
  obtain ⟨b,m,hm,hb⟩ := h.exists_full
  obtain ⟨e,he⟩ := hm.exists_circle_prod_homeomorph
  refine ⟨b,m,(Homeomorph.Set.univ _).symm.trans e,hm,?_,hb⟩
  exact fun x => he x

end Wormholes.Source.SmoothStack.GermRep
