module

public import Wormholes.SourceEnrichedDescent

/-!
# Flabbiness from isofibrant restrictions

In a split presheaf of groupoids the isofibration condition on a
restriction functor says that every isomorphism out of the restriction
of an object lifts, with the given source. When a partial family covers
an open subobject, sheaf gluing followed by this lifting property gives
flabbiness. This implication uses the sheaf conditions for objects and
morphisms. It does not use effective descent.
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

/-- A restriction functor lifts every change of a fixed object. -/
def LiftsChanges (F : Cᵒᵖ ⥤ Cat.{v',u'}) {U S : C} (m : U ⟶ S) : Prop :=
  ∀ x : F.obj (op S), Function.Surjective (map (F.map m.op) (x := x))

theorem glue [F.toPseudofunctor'.IsPrestack J]
    (ho : Presheaf.IsSheaf J (F ⋙ Cat.objects)) (hf : Sieve.ofArrows _ f ∈ J S)
    (x : F.obj (op S)) (s : ∀ i, From ((R (f i)).toFunctor.obj x))
    (hs : ∀ i j, Match (DescentData.ofObj (F := pseudofunctor) (f := f) x) ⟨i,s i⟩ ⟨j,s j⟩) :
    ∃ a : From x, ∀ i, map (R (f i)) a = s i := by
  let D := DescentData.ofObj (F := pseudofunctor) (f := f) x
  obtain ⟨y,t,ht⟩ := glue_targets D ho hf hs
  have h (i j : ι) : Match D ⟨i,⟨_,t i⟩⟩ ⟨j,⟨_,t j⟩⟩ := by
    erw [ht,ht]
    exact hs i j
  let b : ((pseudofunctor).toDescentData f).obj x ⟶ ((pseudofunctor).toDescentData f).obj y :=
    { hom := t
      comm := fun _ q _ _ g k hg hk => comm D y t h q g k hg hk }
  let ff := (pseudofunctor).fullyFaithfulToDescentData f hf
  refine ⟨⟨y,ff.preimage b⟩,fun i => ?_⟩
  have e : (R (f i)).toFunctor.map (ff.preimage b) = t i :=
    congrArg (fun a => DescentData.Hom.hom a i) (ff.map_preimage b)
  exact (congrArg (fun a => (⟨_,a⟩ : From ((R (f i)).toFunctor.obj x))) e).trans (ht i)

private theorem map_compare {A B : Cat.{v',u'}} {L M : A ⟶ B} (e : L = M) (x : A) :
    ∃ h : M.toFunctor.obj x = L.toFunctor.obj x,
      ∀ s : From x, map M s = pre (eqToHom h) (map L s) := by
  subst M
  exact ⟨rfl,fun s => (pre_id (map L s)).symm⟩

private theorem pre_inj {A : Cat.{v',u'}} {x y : A} (e : x = y) :
    Function.Injective (pre (eqToHom e)) := by
  subst y
  simp [Function.Injective]

/-- It suffices that every family cover a subobject over which changes lift. -/
theorem Flabby.of_factorizations [F.toPseudofunctor'.IsPrestack J]
    (ho : Presheaf.IsSheaf J (F ⋙ Cat.objects))
    (h : ∀ {S : C} {ι : Type t} {X : ι → C} (f : ∀ i, X i ⟶ S),
      ∃ (U : C) (m : U ⟶ S) (g : ∀ i, X i ⟶ U), Sieve.ofArrows X g ∈ J U ∧
        (∀ i, g i ≫ m = f i) ∧ LiftsChanges F m) : Flabby.{t} F := by
  intro S x ι X f s hs
  obtain ⟨U,m,g,hg,he,hl⟩ := h f
  let y := (R m).toFunctor.obj x
  have e (i : ι) : R (f i) = R m ≫ R (g i) := by
    rw [← he,op_comp,F.map_comp]
  choose a ha using fun i => map_compare (e i) x
  let u (i : ι) : From ((R (g i)).toFunctor.obj y) := pre (eqToHom (a i)) (s i)
  have hu (i j : ι) : Match (DescentData.ofObj (F := pseudofunctor) (f := g) y) ⟨i,u i⟩ ⟨j,u j⟩ := by
    intro W q k l hk hl
    have hk' : k ≫ f i = q ≫ m := by rw [← he,← Category.assoc,hk]
    have hl' : l ≫ f j = q ≫ m := by rw [← he,← Category.assoc,hl]
    obtain ⟨p,hp⟩ := strict_hom x (q ≫ m) k l hk' hl'
    obtain ⟨r,hr⟩ := strict_hom y q k l hk hl
    change map (R k) (u i) = pre _ (map (R l) (u j))
    unfold u
    erw [map_pre,map_pre,hs (q ≫ m) k l hk' hl',pre_pre,pre_pre,
      hp,hr,eqToHom_map,eqToHom_map,eqToHom_trans,eqToHom_trans]
    rfl
  obtain ⟨b,hb⟩ := glue ho hg y u hu
  obtain ⟨c,rfl⟩ := hl x b
  refine ⟨c,fun i => pre_inj (a i) ?_⟩
  exact (ha i c).symm.trans (hb i)

end Wormholes.Source.Change
