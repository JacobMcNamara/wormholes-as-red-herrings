module

public import Wormholes.SourceEnrichedCocycle
public import Mathlib.CategoryTheory.Sites.Descent.Precoverage

/-!
# Stack descent from split, fibrant groupoid data

A sheaf of objects, sheaves of morphisms and flabbiness of changes of
representative suffice for groupoid descent on a site with a basis of
covering families of monomorphisms. First change the local objects so
that their targets agree strictly. The sheaf condition then provides
a global object. Its descent isomorphism remembers the original cocycle.
-/

@[expose] public section

namespace Wormholes.Source.Change

open CategoryTheory Opposite Pseudofunctor

universe t u v u' v'
variable {C : Type u} [Category.{v} C] {F : Cᵒᵖ ⥤ Cat.{v',u'}}
  {ι : Type t} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}
  {J : GrothendieckTopology C}

local notation "pseudofunctor" => F.toPseudofunctor'
local notation "R" f:arg => F.map (Quiver.Hom.op f)

private theorem strict_app {A B : Cat.{v',u'}} {f g : A ⟶ B} (e : f = g) (x : A) :
    (eqToIso e).hom.toNatTrans.app x = eqToHom (congrArg (fun k : A ⟶ B =>
      k.toFunctor.obj x) e) := by
  subst g
  rfl

theorem strict_comp {T U : C} (g : U ⟶ T) (k : T ⟶ S)
    (q : U ⟶ S) (h : g ≫ k = q) (x : F.obj (op S)) :
    ∃ e, (((pseudofunctor).mapComp' k.op.toLoc g.op.toLoc q.op.toLoc
      (by rw [← Quiver.Hom.comp_toLoc,← op_comp,h])).hom.toNatTrans.app x) = eqToHom e := by
  subst q
  erw [(pseudofunctor).mapComp'_eq_mapComp k.op.toLoc g.op.toLoc]
  exact ⟨_,strict_app (F.map_comp k.op g.op) x⟩

theorem strict_hom (x : F.obj (op S)) {W : C} (q : W ⟶ S) {i j : ι}
    (g : W ⟶ X i) (k : W ⟶ X j) (hg : g ≫ f i = q) (hk : k ≫ f j = q) :
    ∃ e, (DescentData.ofObj (F := pseudofunctor) (f := f) x).hom q g k hg hk = eqToHom e := by
  obtain ⟨a,ha⟩ := strict_comp g (f i) q hg x
  obtain ⟨b,hb⟩ := strict_comp k (f j) q hk x
  refine ⟨a.symm.trans b,?_⟩
  erw [DescentData.ofObj_hom,hb, ← cancel_epi (eqToHom a), ← ha, ← reassoc_of% Cat.Hom₂.comp_app,
    Iso.hom_inv_id, Cat.Hom₂.id_app, Category.id_comp, ha,eqToHom_trans]

variable (D : F.toPseudofunctor'.DescentData f)

theorem glue_targets (ho : Presheaf.IsSheaf J (F ⋙ Cat.objects))
    (hf : Sieve.ofArrows X f ∈ J S)
    {s : ∀ i, From (D.obj i)} (hs : ∀ i j, Match D ⟨i,s i⟩ ⟨j,s j⟩) :
    ∃ x : F.obj (op S), ∃ t : ∀ i, D.obj i ⟶ (R (f i)).toFunctor.obj x,
      ∀ i, (⟨_,t i⟩ : From (D.obj i)) = s i := by
  have h := (isSheaf_iff_isSheaf_of_type _ _).mp ho
  have hh := h.isSheafFor (Presieve.ofArrows X f) hf
  obtain ⟨x,hx,_⟩ := (Presieve.isSheafFor_arrows_iff _ _).mp hh
    (fun i => (s i).1) (fun i j W g k e =>
      congrArg Sigma.fst (hs i j (k ≫ f j) g k e rfl))
  refine ⟨x,fun i => (s i).2 ≫ eqToHom (hx i).symm,fun i => ?_⟩
  exact pre_eqToHom _ _

/-- A compatible choice with a common target gives a morphism of
descent data, with the specified components. -/
theorem comm (x : F.obj (op S)) (t : ∀ i, D.obj i ⟶ (R (f i)).toFunctor.obj x)
    (h : ∀ i j, Match D ⟨i,⟨_,t i⟩⟩ ⟨j,⟨_,t j⟩⟩)
    {W : C} (q : W ⟶ S) {i j : ι} (g : W ⟶ X i) (k : W ⟶ X j)
    (hg : g ≫ f i = q) (hk : k ≫ f j = q) :
    (R g).toFunctor.map (t i) ≫
    (DescentData.ofObj (F := pseudofunctor) (f := f) x).hom q g k hg hk =
      D.hom q g k hg hk ≫ (R k).toFunctor.map (t j) := by
  obtain ⟨e,he⟩ := strict_hom x q g k hg hk
  erw [he]
  exact eq_of_pre (h i j q g k hg hk) e

variable [hG : ∀ X : C, IsGroupoid (F.obj (op X))]

/-- Effective descent along a covering family of monomorphisms. -/
theorem effective [∀ i, Mono (f i)] (ho : Presheaf.IsSheaf J (F ⋙ Cat.objects))
    (hF : Flabby.{max t u v u' v'} F) (hf : Sieve.ofArrows X f ∈ J S) :
    ∃ x, Nonempty (D ≅ ((pseudofunctor).toDescentData f).obj x) := by
  obtain ⟨s,hs⟩ := compatible_changes D hF
  obtain ⟨x,t,ht⟩ := glue_targets D ho hf hs
  have h (i j : ι) : Match D ⟨i,⟨_,t i⟩⟩ ⟨j,⟨_,t j⟩⟩ := by
    erw [ht,ht]
    exact hs i j
  have hi (i : ι) : IsIso (t i) := (hG (X i)).all_isIso _
  refine ⟨x,⟨DescentData.isoMk (fun i => @asIso _ _ _ _ (t i) (hi i)) ?_⟩⟩
  exact fun _ q _ _ g k hg hk => comm D x t h q g k hg hk

/-- Once the morphisms also form sheaves, the comparison with descent
data on any such family is an equivalence. -/
theorem stack_for [F.toPseudofunctor'.IsPrestack J] [∀ i, Mono (f i)]
    (ho : Presheaf.IsSheaf J (F ⋙ Cat.objects)) (hF : Flabby.{max t u v u' v'} F)
    (hf : Sieve.ofArrows X f ∈ J S) :
    (pseudofunctor).IsStackFor (Presieve.ofArrows X f) := by
  rw [isStackFor_ofArrows_iff]
  have ff := (pseudofunctor).fullyFaithfulToDescentData f hf
  have := ff.full
  have := ff.faithful
  have : ((pseudofunctor).toDescentData f).EssSurj := ⟨fun D => by
    obtain ⟨x,⟨e⟩⟩ := effective D ho hF hf
    exact ⟨x,⟨e.symm⟩⟩⟩
  exact {}

/-- It suffices that every covering sieve contain a covering family of
monomorphisms. This includes open covers on the smooth site. -/
theorem stack [F.toPseudofunctor'.IsPrestack J]
    (ho : Presheaf.IsSheaf J (F ⋙ Cat.objects)) (hF : Flabby.{max t u v u' v'} F)
    (basis : ∀ (S : C) (Q : Sieve S), Q ∈ J S →
      ∃ (ι : Type t) (X : ι → C) (f : ∀ i, X i ⟶ S),
        (∀ i, Mono (f i)) ∧ Sieve.ofArrows X f ∈ J S ∧ ∀ i, Q (f i)) :
    (pseudofunctor).IsStack J := by
  refine IsStack.of_isStackFor fun S Q hR => ?_
  obtain ⟨ι,X,f,hm,hf,h⟩ := basis S Q hR
  apply IsStackFor.of_le (pseudofunctor) (stack_for ho hF hf) (J := J) hf
  rintro _ _ ⟨i⟩
  exact h i

end Wormholes.Source.Change
