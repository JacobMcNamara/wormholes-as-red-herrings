module

public import Wormholes.SourceSpaceDiagram
public import Wormholes.SourceWeakPushout
import Mathlib.AlgebraicTopology.FundamentalGroupoid.PUnit

/-!
# Descent for path groupoids on a cover by two monomorphisms

Homotopy descent gives a full and essentially surjective restriction
functor to the groupoid of descent data. For disjoint covers we
also prove faithfulness. To compare the two restrictions to the
overlap, follow one pullback homotopy and the inverse of the other.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.SpaceDiagram

open CategoryTheory Opposite PathDescent TauCeti

universe u v w
variable {C : Type u} [Category.{v} C] (F : SpaceDiagram.{u,v,w} Cᵒᵖ)
  {S O : C} {X : Bool → C} {f : ∀ i, X i ⟶ S}
  {p : O ⟶ X false} {q : O ⟶ X true}

local notation "Π₁" => FundamentalGroupoid.map

instance groupoids (S : C) : IsGroupoid (F.value.obj (.mk (op S))) :=
  inferInstanceAs (IsGroupoid (FundamentalGroupoid (F.obj (op S))))

def over {A B D : C} (i : A ⟶ B) (j : B ⟶ D) (k : A ⟶ D) (e : i ≫ j = k) :
    (F.map k.op).Homotopy ((F.map i.op).comp (F.map j.op)) :=
  (F.comp j.op i.op).cast (congrArg (fun r => F.map r.op) e) rfl

/-- The actual homotopy on a commutative square. -/
def transition (sq : IsPullback p q (f false) (f true)) :
    ((F.map p.op).comp (F.map (f false).op)).Homotopy
      ((F.map q.op).comp (F.map (f true).op)) :=
  (F.over p (f false) (p ≫ f false) rfl).symm.trans
    (F.over q (f true) (p ≫ f false) sq.w.symm)

theorem over_hom {A B D : C} (i : A ⟶ B) (j : B ⟶ D) (k : A ⟶ D) (e : i ≫ j = k)
    (x : FundamentalGroupoid (F.obj (op D))) :
    (F.value.mapComp' j.op.toLoc i.op.toLoc k.op.toLoc (by rw [← e]; rfl)).hom.toNatTrans.app x =
      arrow ((F.over i j k e).evalAt x.as) := by
  subst k
  erw [F.value.mapComp'_eq_mapComp]
  rfl

theorem over_inv {A B D : C} (i : A ⟶ B) (j : B ⟶ D) (k : A ⟶ D) (e : i ≫ j = k)
    (x : FundamentalGroupoid (F.obj (op D))) :
    (F.value.mapComp' j.op.toLoc i.op.toLoc k.op.toLoc (by rw [← e]; rfl)).inv.toNatTrans.app x =
      arrow ((F.over i j k e).symm.evalAt x.as) := by
  subst k
  erw [F.value.mapComp'_eq_mapComp]
  rfl

theorem transition_eq (sq : IsPullback p q (f false) (f true))
    (x : FundamentalGroupoid (F.obj (op S))) :
    ((F.value.toDescentData f).obj x).hom (p ≫ f false) p q rfl sq.w.symm =
      arrow ((F.transition sq).evalAt x.as) := by
  unfold transition
  rw [eval_trans]
  exact congrArg₂ (fun a b => a ≫ b) (F.over_inv p (f false) _ rfl x)
    (F.over_hom q (f true) _ sq.w.symm x)

/-- Empty and binary covers in spaces. The comparison for a disjoint
cover has no intersection term. -/
structure Excision (J : GrothendieckTopology C) : Prop where
  empty : ∀ {S : C}, (⊥ : Sieve S) ∈ J S →
    (ContinuousMap.const (F.obj (op S)) PUnit.unit.{1}).IsWeakHomotopyEquivalence
  binary : ∀ {S O : C} {X : Bool → C} {f : ∀ i, X i ⟶ S} [∀ i, Mono (f i)]
    {p : O ⟶ X false} {q : O ⟶ X true} (sq : IsPullback p q (f false) (f true)),
    Sieve.ofArrows X f ∈ J S →
    (HomotopyPullback.lift (F.map (f false).op) (F.map (f true).op) (F.transition sq)).IsWeakHomotopyEquivalence
  disjoint : ∀ {S O : C} {X : Bool → C} {f : ∀ i, X i ⟶ S} [∀ i, Mono (f i)]
    {p : O ⟶ X false} {q : O ⟶ X true}, IsPullback p q (f false) (f true) →
    Sieve.ofArrows X f ∈ J S → (⊥ : Sieve O) ∈ J O →
    ((F.map (f false).op).prodMk (F.map (f true).op)).IsWeakHomotopyEquivalence

variable {F} {J : GrothendieckTopology C}

/-- Descent of the one-dimensional truncation, including every transition
on the overlap. No bound on the homotopy groups of sections is needed. -/
theorem Excision.fullDescent (h : F.Excision J) : FullDescent F.value J where
  inhabited {S} hs := by
    obtain ⟨x,-⟩ := (h.empty hs).exists_joined PUnit.unit
    exact ⟨FundamentalGroupoid.mk x⟩
  unique {S} hs x y := by
    have e := paths (h.empty hs) x y
    obtain ⟨p,hp⟩ := e.surjective (𝟙 (FundamentalGroupoid.mk PUnit.unit))
    exact ⟨⟨⟨p⟩,fun _ => e.injective (Subsingleton.elim _ _)⟩⟩
  effective {S O X f} _ {p q} sq hf x a := by
    obtain ⟨z,u,v,e⟩ := effective_cone (F.transition sq) (h.binary sq hf) (x false) (x true) a
    let u' := Groupoid.inv u
    let v' := Groupoid.inv v
    let t : ∀ i, x i ⟶ (F.value.map (f i).op.toLoc).toFunctor.obj z :=
      fun i => Bool.rec u' v' i
    refine ⟨z,t,?_⟩
    erw [F.transition_eq sq]
    have h₁ := IsIso.of_groupoid u
    have h₂ := IsIso.of_groupoid v
    change (Π₁ (F.map p.op)).map (Groupoid.inv u) ≫ _ =
      a ≫ (Π₁ (F.map q.op)).map (Groupoid.inv v)
    erw [Groupoid.inv_eq_inv,Groupoid.inv_eq_inv,Functor.map_inv,Functor.map_inv,
      ← cancel_epi ((Π₁ (F.map p.op)).map u), IsIso.hom_inv_id_assoc,← Category.assoc,e,
      Category.assoc,IsIso.hom_inv_id,Category.comp_id]
  full {S O X f} _ {p q} sq hf z z' d e := by
    unfold Binary.Matches at e
    erw [F.transition_eq sq,F.transition_eq sq] at e
    obtain ⟨a,hl,hr⟩ := fill_cone (F.transition sq) (h.binary sq hf) z z' (d false) (d true) e
    exact ⟨a,fun i => by cases i; exact hl; exact hr⟩
  disjoint {S O X f} _ {p q} sq hf ho z z' a b e :=
    pair_injective (h.disjoint sq hf ho) (x := z) (y := z') (e false) (e true)

end Wormholes.Source.SpaceDiagram
