module

public import Wormholes.SourceTraceComponentsExtension
public import Wormholes.SourceTraceComponentsOrbit

/-!
# Thermal self-gluing as a quotient of the 𝓧-structure invariant under time translations

A closed class represents the gluing of the two sides of a cylinder region if
and only if it is the quotient of the entire 𝓧-structure invariant under time translations by
the corresponding deck transformation. The quotient is specified by
a surjective local diffeomorphism of 𝓧-manifolds intertwining the
generator and identifying precisely the integer orbits on points.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory

universe u v h u' v' b
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel} {Y Z : sources.XManifold}
  {SpatialFactor : Type b} [TopologicalSpace SpatialFactor] {translations : TimeTranslationsOnProduct sources
    SpatialFactor} {a : translations.VerticalAut} {t : ℝ}

local notation "germFunctor" => germs sources
local notation "germOf" => Functor.obj (germs sources)

namespace TimeTranslationsOnProduct

def cylinderRegionProjection (t : ℝ) (q : translations.ambient ⟶ Y) : translations.cylinderRegion t ⟶
    (wholeManifold sources).obj Y :=
  ⟨q, fun _ _ => Set.mem_univ _⟩

namespace VerticalAut

structure IsDeckQuotient (a : translations.VerticalAut) (t : ℝ) (q : translations.ambient ⟶ Y) : Prop where
  period : (a.deck t).hom ≫ q = q
  onto : Function.Surjective q.base.toFun
  fibers : ∀ x y, q.base x = q.base y → ∃ n : ℤ, (a.power t n).base x = y

namespace IsDeckQuotient

variable {q : translations.ambient ⟶ Y} (h : a.IsDeckQuotient t q)
include h

theorem point_power (n : ℤ) (x : translations.ambient.base.space) :
    q.base ((a.power t n).base x) = q.base x :=
  congrArg (fun z : translations.ambient ⟶ Y => z.base x) (a.power_invariant h.period n)

theorem point_eq_iff_timeMod (x y : translations.ambient.base.space) :
    q.base x = q.base y ↔ translations.timeMod t x = translations.timeMod t y := by
  rw [a.timeMod_eq_iff]
  refine ⟨h.fibers x y,?_⟩
  rintro ⟨n,rfl⟩
  exact (h.point_power n x).symm

theorem descend {f : translations.ambient ⟶ Z} (hf : (a.deck t).hom ≫ f = f) :
    ∃! g : Y ⟶ Z, q ≫ g = f := by
  apply descend_of_orbits q f h.onto
  intro x y e
  obtain ⟨n,hn⟩ := h.fibers x y e
  exact ⟨_,hn,a.power_invariant h.period n,a.power_invariant hf n⟩

theorem cylinderRegion_onto (ht : 0 < t) (y : Y.base.space) :
    ∃ x : (translations.cylinderRegion t).carrier, q.base x.val = y := by
  obtain ⟨x,rfl⟩ := h.onto y
  obtain ⟨n,z,rfl⟩ := a.exists_power_cylinderRegion ht x
  exact ⟨z,(h.point_power n z.val).symm⟩

private theorem universal (ht : 0 < t) {T : sources.GermRep}
    (z : germOf (translations.cylinderRegion t) ⟶ germOf T) (hz : (germFunctor).map (a.deckInclusion ht) ≫
      z = translations.start ht ≫ z) :
    ∃! w : germOf ((wholeManifold sources).obj Y) ⟶ germOf T,
      (germFunctor).map (translations.cylinderRegionProjection t q) ≫ w = z := by
  obtain ⟨f,⟨hf,ef⟩,_⟩ := a.existsUnique_extension hz
  obtain ⟨w,hw,uw⟩ := h.descend ef
  let u : (wholeManifold sources).obj Y ⟶ T := ⟨w,by
    intro y _
    obtain ⟨x,rfl⟩ := h.cylinderRegion_onto ht y
    change (q ≫ w).base x.val ∈ _
    rw [hw]
    exact f.valid x.property⟩
  have he : translations.cylinderRegionProjection t q ≫ u = f := hom_ext hw
  refine ⟨(germFunctor).map u,?_,?_⟩
  · dsimp only
    rw [← Functor.map_comp,he,hf]
  · intro v hv
    obtain ⟨v,rfl⟩ := (map_bijective_of_full ((wholeManifold sources).obj Y) T rfl).2 v
    have e : (a.deck t).hom ≫ (translations.cylinderRegionProjection t q ≫ v).arrow =
        (translations.cylinderRegionProjection t q ≫ v).arrow := by
      change (a.deck t).hom ≫ q ≫ v.arrow = q ≫ v.arrow
      erw [← Category.assoc,h.period]
    have he' : translations.cylinderRegionProjection t q ≫ v = f :=
      a.periodic_ext ht e ef (by rw [Functor.map_comp,hf]; exact hv)
    exact congrArg (germFunctor).map (hom_ext (uw v.arrow (congrArg Hom.arrow he')))

/-- Every such orbit map coequalizes the end germs universally, with
no prior assumption on the existence of the self-gluing. -/
theorem selfGluingCoequalizer (ht : 0 < t) :
    SelfGluingCoequalizer ((germFunctor).map (a.deckInclusion ht)) (translations.start ht)
      ((germFunctor).map (translations.cylinderRegionProjection t q)) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [start,← Functor.map_comp,← Functor.map_comp]
    exact congrArg (germFunctor).map (hom_ext (h.period.trans (Category.id_comp q).symm))
  · intro R z hz
    let e := Localization.Construction.objEquiv (shrink sources)
    exact h.universal ht (T := e.symm R) z hz
  · intro y
    obtain ⟨x,hx⟩ := h.cylinderRegion_onto ht y.val
    exact ⟨x,Subtype.ext ((point_map_val _ _).trans hx)⟩
  · intro x y e
    have eq := congrArg Subtype.val e
    rw [point_map_val,point_map_val] at eq
    exact (a.timeMod_eq_iff_endpoints ht x y).mp ((h.point_eq_iff_timeMod _ _).mp eq)

theorem exists_homeomorph [CompactSpace SpatialFactor] (ht : 0 < t) :
    ∃ e : Y.base.space ≃ₜ AddCircle t × SpatialFactor, ∀ x, e (q.base x) = translations.timeMod t x := by
  obtain ⟨e,he⟩ := (h.selfGluingCoequalizer ht).exists_circle_prod_homeomorph
  refine ⟨(Homeomorph.Set.univ _).symm.trans e,?_⟩
  intro x
  obtain ⟨n,z,rfl⟩ := a.exists_power_cylinderRegion ht x
  rw [h.point_power,a.timeMod_power]
  exact he z

end IsDeckQuotient
end VerticalAut
end TimeTranslationsOnProduct

theorem SelfGluingCoequalizer.exists_deck_quotient {ht : 0 < t}
    {m : germOf (translations.cylinderRegion t) ⟶ germOf ((wholeManifold sources).obj Y)}
    (h : SelfGluingCoequalizer ((germFunctor).map (a.deckInclusion ht)) (translations.start ht) m) :
    ∃ q : translations.ambient ⟶ Y, a.IsDeckQuotient t q ∧
      (germFunctor).map (translations.cylinderRegionProjection t q) = m := by
  obtain ⟨f,⟨rfl,hf⟩,_⟩ := a.existsUnique_extension h.agree
  refine ⟨f.arrow,⟨hf,?_,?_⟩,rfl⟩
  · intro y
    obtain ⟨x,hx⟩ := h.onto ⟨y,Set.mem_univ _⟩
    exact ⟨x.val,(point_map_val f x).symm.trans (congrArg Subtype.val hx)⟩
  · intro x y e
    obtain ⟨i,u,rfl⟩ := a.exists_power_cylinderRegion ht x
    obtain ⟨j,v,rfl⟩ := a.exists_power_cylinderRegion ht y
    have inv (n : ℤ) (x : translations.ambient.base.space) :
        f.arrow.base ((a.power t n).base x) = f.arrow.base x :=
      congrArg (fun q : translations.ambient ⟶ Y => q.base x) (a.power_invariant hf n)
    rw [inv,inv] at e
    rw [← a.timeMod_eq_iff,a.timeMod_power,a.timeMod_power,← h.point_eq_iff_timeMod]
    exact Subtype.ext (by rw [point_map_val,point_map_val]; exact e)

/-- Characterization independent of any chosen self-gluing. -/
theorem ClosureClass.iff_deck_quotient {ht : 0 < t} {closedClass : sources.ClosedIsoClass} :
    ClosureClass ((germFunctor).map (a.deckInclusion ht)) (translations.start ht) closedClass ↔
      ∃ (b : sources.ClosedXManifold) (q : translations.ambient ⟶ sources.underlying b),
        a.IsDeckQuotient t q ∧ sources.classOf b.1 b.2 = closedClass := by
  constructor
  · intro h
    obtain ⟨b,m,hm,hb⟩ := h.exists_full
    obtain ⟨q,hq,_⟩ := hm.exists_deck_quotient
    exact ⟨b,q,hq,hb⟩
  · rintro ⟨b,q,hq,rfl⟩
    exact ⟨_,_,hq.selfGluingCoequalizer ht,b,⟨Iso.refl _⟩,rfl⟩

end Wormholes.Source.SmoothStack.GermRep
