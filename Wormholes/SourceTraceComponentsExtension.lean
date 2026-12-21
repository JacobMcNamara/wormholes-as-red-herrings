module

public import Wormholes.SourceTraceComponentsBand
public import Wormholes.SourceTraceComponentsCover
public import Wormholes.SourceTraceComponentsPeriod
public import Wormholes.SourceTimeLiftsBand

/-!
# Extending a germ periodically on ℝ × B

Restricting to the closed fundamental domain gives a bijection
between periodic 𝓧-preserving local diffeomorphisms and germs
agreeing at the two ends under the given identification. An open
representative may have arbitrarily small collars. Its translates
still cover the cylinder.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SmoothStack.GermRep.TimeTranslationsOnProduct.VerticalAut

open CategoryTheory Set

universe u v h u' v' b
variable {VectorSpace : Type v} {ModelSpace : Type h} [NormedAddCommGroup VectorSpace]
  [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  {sources : SmoothStack.{u,v,h,v',u'} smoothModel} {Y : sources.GermRep}
  {SpatialFactor : Type b} [TopologicalSpace SpatialFactor] {translations : TimeTranslationsOnProduct sources
    SpatialFactor} {a : translations.VerticalAut} {t : ℝ}

local notation "germFunctor" => germs sources
local notation "germOf" => Functor.obj (germs sources)

namespace Band
variable (p : a.Band t Y)

def translate (n : ℤ) : part translations.ambient p.dom ⟶ translations.ambient :=
    enter translations.ambient p.dom ≫ a.power t n

theorem translate_injective (n : ℤ) : Function.Injective (p.translate n).base.toFun :=
  (a.power_injective t n).comp Subtype.val_injective

theorem cover (ht : 0 < t) (x : translations.ambient.base.space) :
    ∃ n, x ∈ range (p.translate n).base.toFun := by
  obtain ⟨n,z,hz⟩ := a.exists_power_cylinderRegion ht x
  exact ⟨n,⟨z.val,p.covers z.property⟩,hz⟩

private theorem lower_agree (ht : 0 < t) {T : sources.XManifold} [Nonempty T.base.space]
    {i j : ℤ} (hij : i < j) (l r : T ⟶ part translations.ambient p.dom)
    (e : l ≫ p.translate i = r ≫ p.translate j) : l ≫ p.app = r ≫ p.app := by
  obtain ⟨x⟩ := ‹Nonempty T.base.space›
  have hx : translations.coordinates ((a.power t i).base (l.base x).val) =
      translations.coordinates ((a.power t j).base (r.base x).val) :=
    congrArg (fun u : T ⟶ translations.ambient => translations.coordinates (u.base x)) e
  rw [a.power_coord, a.power_coord, Prod.mk.injEq, zsmul_eq_mul, zsmul_eq_mul] at hx
  have hj : j = 1 + i := by
    by_contra hn
    have hge : i + 2 ≤ j := by omega
    have hr : (i : ℝ) + 2 ≤ j := by exact_mod_cast hge
    linarith [hx.1,(p.thin (l.base x)).2,(p.thin (r.base x)).1,
      mul_le_mul_of_nonneg_right hr ht.le]
  have hm : IsIso (a.power t i) := (Aut.of (a.deck t) ^ i).asIso.isIso_hom
  symm
  apply p.agree
  apply (cancel_mono (a.power t i)).mp
  rw [hj, translate, translate, a.power_add, a.power_one] at e
  simpa only [Category.assoc] using e.symm

theorem overlap (ht : 0 < t) {T : sources.XManifold} (i j : ℤ) (l r : T ⟶ part translations.ambient p.dom)
    (e : l ≫ p.translate i = r ≫ p.translate j) : l ≫ p.app = r ≫ p.app := by
  cases isEmpty_or_nonempty T.base.space with
  | inl h => exact TimeTranslationLifts.empty_ext _ _
  | inr h =>
    rcases lt_trichotomy i j with hij|rfl|hji
    · exact p.lower_agree ht hij l r e
    · have : Mono (p.translate i).base :=
        Wormholes.Spatial.Germ.Spacetime.mono_of_injective _ (p.translate_injective i)
      have := mono_of_base (p.translate i)
      rw [(cancel_mono (p.translate i)).mp e]
    · exact (p.lower_agree ht hji r l e.symm).symm

theorem extend (ht : 0 < t) :
    ∃ q : translations.ambient ⟶ Y.ambient, enter translations.ambient p.dom ≫ q = p.app ∧ (a.deck t).hom ≫
      q = q := by
  obtain ⟨q,hq,hu⟩ := glue_embeddings (U := fun _ : ℤ => part translations.ambient p.dom)
    p.translate p.translate_injective (p.cover ht) (fun _ => p.app) (p.overlap ht)
  refine ⟨q,by simpa only [translate,power_zero,Category.comp_id] using hq 0,?_⟩
  apply hu
  intro i
  have e : p.translate (i+1) = p.translate i ≫ (a.deck t).hom := by
    rw [translate,a.power_add,a.power_one,translate,Category.assoc]
  rw [← Category.assoc,← e,hq]

end Band

variable (a)

theorem periodic_ext (ht : 0 < t) {f g : translations.cylinderRegion t ⟶ Y}
    (hf : (a.deck t).hom ≫ f.arrow = f.arrow) (hg : (a.deck t).hom ≫ g.arrow = g.arrow)
    (e : (germFunctor).map f = (germFunctor).map g) : f = g := by
  obtain ⟨T,s,hs,he⟩ := (map_eq_iff _ _).mp e
  let p (n : ℤ) := s.arrow ≫ a.power t n
  have hi (n : ℤ) : Function.Injective (p n).base.toFun := (a.power_injective t n).comp hs.1
  have hp (x : translations.ambient.base.space) : ∃ n, x ∈ range (p n).base.toFun := by
    obtain ⟨n,y,hy⟩ := a.exists_power_cylinderRegion ht x
    obtain ⟨z,_,hz⟩ := hs.2 y.property
    exact ⟨n,z,(congrArg (a.power t n).base.toFun hz).trans hy⟩
  have h (i : ℤ) : p i ≫ f.arrow = p i ≫ g.arrow := by
    unfold p
    rw [Category.assoc,a.power_invariant hf,
      Category.assoc,a.power_invariant hg]
    exact congrArg Hom.arrow he
  apply hom_ext
  exact (glue_embeddings (U := fun _ : ℤ => T.ambient) p hi hp (fun i => p i ≫ g.arrow)
    (fun _ _ _ _ eq => by rw [← Category.assoc,eq,Category.assoc])).unique h (fun _ => rfl)

/-- The equalities are of 𝓧-preserving local diffeomorphisms and germs, including the
identifications of the 𝓧-structures. -/
theorem existsUnique_extension {ht : 0 < t} {m : germOf (translations.cylinderRegion t) ⟶ germOf Y}
    (h : (germFunctor).map (a.deckInclusion ht) ≫ m = translations.start ht ≫ m) :
    ∃! f : translations.cylinderRegion t ⟶ Y, (germFunctor).map f = m ∧ (a.deck t).hom ≫ f.arrow = f.arrow := by
  obtain ⟨p,rfl⟩ := a.exists_band h
  obtain ⟨q,hq,eq⟩ := p.extend ht
  let f : translations.cylinderRegion t ⟶ Y := ⟨q,by
    intro x hx
    let y : p.dom := ⟨x,p.covers hx⟩
    have e : q.base x = p.app.base y :=
      congrArg (fun u : part translations.ambient p.dom ⟶ Y.ambient => u.base y) hq
    rw [e]
    exact p.valid y hx⟩
  have hf : (germFunctor).map f = p.toChart.germ := by
    have := shrink_iso _ ((translations.cylinderRegion t).incl_shrink p.dom p.covers)
    apply (cancel_epi ((germFunctor).map ((translations.cylinderRegion t).incl p.dom))).mp
    rw [← Functor.map_comp,p.toChart.incl_germ]
    exact congrArg (germFunctor).map (hom_ext hq)
  exact ⟨f,⟨hf,eq⟩,fun g hg => a.periodic_ext ht hg.2 eq (hg.1.trans hf.symm)⟩

end Wormholes.Source.SmoothStack.GermRep.TimeTranslationsOnProduct.VerticalAut
