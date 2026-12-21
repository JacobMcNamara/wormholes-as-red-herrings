module

public import Wormholes.SourceTraceComponentsDeck
public import Wormholes.SourceGermAgree

/-!
# Extending a fundamental domain across the identified boundary

A germ map coequalizing the ends of the cylinder region extends to an open
neighborhood of the cylinder region. We shrink that neighborhood so only adjacent
translates can intersect and the 𝓧-preserving local diffeomorphisms agree everywhere
on these intersections. The width of the collar may vary in space.
-/

@[expose] public section

namespace Wormholes.Source.SmoothStack.GermRep

open CategoryTheory TopologicalSpace Set Wormholes.Spatial.Germ

universe u v h u' v' b
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel}
  {S X Y R : sources.GermRep}

local notation "germFunctor" => germs sources
local notation "germOf" => Functor.obj (germs sources)

/-- Equality of the composites of two actual maps with a germ is
witnessed by a common open refinement of any chosen representative. -/
theorem coequalizes_on_open {f g : S ⟶ X} {m : germOf X ⟶ germOf Y}
    (h : (germFunctor).map f ≫ m = (germFunctor).map g ≫ m) (u : R ⟶ X) (hu : shrink sources u)
    (v : R ⟶ Y) (hv : (germFunctor).map u ≫ m = (germFunctor).map v) :
    ∃ (W : Opens S.ambient.base.space) (_ : S.carrier ⊆ W) (l r : S.patch W ⟶ R),
      l ≫ u = S.incl W ≫ f ∧ r ≫ u = S.incl W ≫ g ∧ l ≫ v = r ≫ v := by
  obtain ⟨D,s,hs,l,hl⟩ := pull_shrink f u hu
  obtain ⟨D',s',hs',r,hr⟩ := pull_shrink (s ≫ g) u hu
  have h₁ : (s' ≫ s) ≫ f = (s' ≫ l) ≫ u := by rw [Category.assoc,hl,Category.assoc]
  have h₂ : (s' ≫ s) ≫ g = r ≫ u := by rw [Category.assoc,hr]
  have e : (germFunctor).map ((s' ≫ l) ≫ v) = (germFunctor).map (r ≫ v) := by
    rw [Functor.map_comp, ← hv, ← Category.assoc, ← Functor.map_comp, ← h₁,
      Functor.map_comp, Category.assoc, h, ← Category.assoc, ← Functor.map_comp,
      h₂, Functor.map_comp, Category.assoc, hv, Functor.map_comp]
  obtain ⟨T,k,hk,he⟩ := (map_eq_iff _ _).mp e
  obtain ⟨W,hw,z,hz⟩ := shrink_refine (k ≫ s' ≫ s)
    ((shrink sources).comp_mem _ _ hk ((shrink sources).comp_mem _ _ hs' hs))
  refine ⟨W,hw,z ≫ k ≫ s' ≫ l,z ≫ k ≫ r,?_,?_,?_⟩
  · simp only [← hz,Category.assoc,hl]
  · simp only [← hz,Category.assoc,hr]
  · simpa only [Category.assoc] using congrArg (fun a => z ≫ a) he

namespace TimeTranslationsOnProduct.VerticalAut
variable {SpatialFactor : Type b} [TopologicalSpace SpatialFactor] {translations :
  TimeTranslationsOnProduct sources SpatialFactor} (a : translations.VerticalAut) {t : ℝ}

structure Band (t : ℝ) (Y : sources.GermRep) extends Chart translations.ambient (translations.cylinderRegion
    t).carrier Y where
  thin : ∀ x : dom, (translations.coordinates x.val).1 ∈ Ioo (-(t/2)) (t+t/2)
  agree : ∀ {T : sources.XManifold} (l r : T ⟶ part translations.ambient dom),
    l ≫ enter translations.ambient dom ≫ (a.deck t).hom = r ≫ enter translations.ambient dom → l ≫ app = r ≫ app

private theorem smaller_band (ht : 0 < t)
    (U W : Opens translations.ambient.base.space) (hU : (translations.cylinderRegion t).carrier ⊆ U)
      (hW : translations.zeroSlice.carrier ⊆ W) :
    ∃ (V : Opens translations.ambient.base.space) (_ : V ≤ U) (_ : (translations.cylinderRegion t).carrier ⊆ V),
      (∀ x : V, (translations.coordinates x.val).1 ∈ Ioo (-(t/2)) (t+t/2)) ∧
      ∀ x ∈ V, (a.deck t).hom.base x ∈ V → x ∈ W := by
  let V : Opens translations.ambient.base.space :=
    ⟨{x | x ∈ U ∧ (translations.coordinates x).1 ∈ Ioo (-(t/2)) (t+t/2) ∧
      (0 < (translations.coordinates x).1 ∨ x ∈ W) ∧ ((translations.coordinates x).1 < t ∨
        (a.deck t).inv.base x ∈ W)},
      U.isOpen.inter ((isOpen_Ioo.preimage translations.coordinates.continuous.fst).inter
        (((isOpen_lt continuous_const translations.coordinates.continuous.fst).union W.isOpen).inter
          ((isOpen_lt translations.coordinates.continuous.fst continuous_const).union
            (W.isOpen.preimage (a.deck t).inv.base.continuous))))⟩
  refine ⟨V,fun _ hx => hx.1,?_,fun x => x.property.2.1,?_⟩
  · intro x hx
    have h : (translations.coordinates x).1 ∈ Icc 0 t := hx
    refine ⟨hU hx,⟨by linarith [h.1],by linarith [h.2]⟩,?_,?_⟩
    · exact h.1.eq_or_lt.elim (fun e => Or.inr (hW e.symm)) Or.inl
    · rcases h.2.eq_or_lt with e|e
      · right
        apply hW
        let y := (a.deck t).inv.base x
        have ey : (a.deck t).hom.base y = x :=
          congrArg (fun r : translations.ambient ⟶ translations.ambient => r.base x) (a.deck t).inv_hom_id
        have eq : t + (translations.coordinates y).1 = (translations.coordinates x).1 :=
          congrArg Prod.fst ((a.deck_coord t y).symm.trans (congrArg translations.coordinates ey))
        change (translations.coordinates y).1 = 0
        linarith
      · exact Or.inl e
  · intro x hx hy
    rcases hx.2.2.1 with hp|hp
    · rcases hy.2.2.2 with hn|hn
      · rw [a.deck_coord] at hn
        exact (not_lt.mpr (le_add_of_nonneg_right hp.le) hn).elim
      · have e : (a.deck t).inv.base ((a.deck t).hom.base x) = x :=
          congrArg (fun r : translations.ambient ⟶ translations.ambient => r.base x) (a.deck t).hom_inv_id
        exact e ▸ hn
    · exact hp

theorem exists_band {ht : 0 < t} {m : germOf (translations.cylinderRegion t) ⟶ germOf Y}
    (h : (germFunctor).map (a.deckInclusion ht) ≫ m = translations.start ht ≫ m) :
    ∃ p : a.Band t Y, p.toChart.germ = m := by
  obtain ⟨p,rfl⟩ := Chart.exists_rep (M := translations.ambient) (K := (translations.cylinderRegion t).carrier) m
  let u := (translations.cylinderRegion t).incl p.dom
  have hu := (translations.cylinderRegion t).incl_shrink p.dom p.covers
  obtain ⟨W,hw,r,l,hr,hl,he⟩ := coequalizes_on_open (g := translations.incomingInclusion ht) h u hu p.leg
    p.incl_germ
  have hl' : l.arrow ≫ enter translations.ambient p.dom = enter translations.ambient W :=
    (congrArg Hom.arrow hl).trans (Category.comp_id _)
  have hr' : r.arrow ≫ enter translations.ambient p.dom = enter translations.ambient W ≫ (a.deck t).hom :=
    congrArg Hom.arrow hr
  obtain ⟨V,hv,cv,thin,adj⟩ := a.smaller_band ht p.dom W p.covers hw
  let q : Chart translations.ambient (translations.cylinderRegion t).carrier Y :=
    ⟨V,cv,withinOpen translations.ambient hv ≫ p.app,by
      intro x hx
      change p.app.base ((withinOpen translations.ambient hv).base x) ∈ _
      rw [withinOpen_base]
      exact p.valid _ hx⟩
  have hq : q.germ = p.germ := by
    apply q.equal_of_agree p cv (le_refl V) hv
    rw [withinOpen_refl,Category.id_comp]
  refine ⟨⟨q,thin,?_⟩,hq⟩
  intro T f g e
  have wf (x : T.base.space) : (f ≫ enter translations.ambient V).base x ∈ W := by
    apply adj _ (f.base x).property
    have eq : (a.deck t).hom.base (f.base x).val = (g.base x).val :=
      congrArg (fun b : T ⟶ translations.ambient => b.base x) e
    exact eq.symm ▸ (g.base x).property
  obtain ⟨b,⟨_,hb⟩,_⟩ := factor_base (f ≫ enter translations.ambient V) (enter translations.ambient W)
    (Spacetime.openLiftTo W _ wf) rfl
  have hf : f ≫ withinOpen translations.ambient hv = b ≫ l.arrow := by
    apply (cancel_mono (enter translations.ambient p.dom)).mp
    erw [Category.assoc,withinOpen_enter,Category.assoc,hl',hb]
  have hg : g ≫ withinOpen translations.ambient hv = b ≫ r.arrow := by
    apply (cancel_mono (enter translations.ambient p.dom)).mp
    erw [Category.assoc,withinOpen_enter,Category.assoc,hr',← Category.assoc,hb,Category.assoc]
    exact e.symm
  change f ≫ withinOpen translations.ambient hv ≫ p.app = g ≫ withinOpen translations.ambient hv ≫ p.app
  erw [← Category.assoc,hf,← Category.assoc g,hg,Category.assoc,Category.assoc]
  exact congrArg (fun z => b ≫ z) (congrArg Hom.arrow he.symm)

end TimeTranslationsOnProduct.VerticalAut
end Wormholes.Source.SmoothStack.GermRep
