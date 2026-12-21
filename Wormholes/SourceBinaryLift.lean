module

public import Wormholes.SourceBinaryMaps
public import Wormholes.SourceTotal

/-!
# Uniqueness of the glued 𝓧-structure with given restrictions

An isomorphism between two gluings, with prescribed values on the pieces,
is uniquely determined. The proof uses descent of morphisms
and invertibility of the identifications on the pieces.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.Binary

open CategoryTheory Opposite Pseudofunctor.CoGrothendieck

universe v u v' u'
variable {C : Type u} [Category.{v} C]
  {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}}

theorem homOver_post {L S : C} (l : L ⟶ S)
    (x : F.obj (.mk (op L))) {z z' : F.obj (.mk (op S))}
    (t : x ⟶ (F.map l.op.toLoc).toFunctor.obj z) (a : z ⟶ z') :
    (⟨l,t⟩ : (.mk L x : F.CoGrothendieck) ⟶ .mk S z) ≫ (ι F S).map a =
      ⟨l,t ≫ (F.map l.op.toLoc).toFunctor.map a⟩ := by
  let k : (.mk L x : F.CoGrothendieck) ⟶ .mk S z' :=
    ⟨l,t ≫ (F.map l.op.toLoc).toFunctor.map a⟩
  refine (show _ = k ≫ 𝟙 _ from ?_).trans (Category.comp_id k)
  refine Hom.ext _ _ ?_ ?_
  · rfl
  change t ≫ (F.map l.op.toLoc).toFunctor.map
      (a ≫ (F.mapId ⟨op S⟩).inv.toNatTrans.app z') ≫
      (F.mapComp (𝟙 S).op.toLoc l.op.toLoc).inv.toNatTrans.app z' =
    ((t ≫ (F.map l.op.toLoc).toFunctor.map a) ≫ (F.map l.op.toLoc).toFunctor.map
      ((F.mapId ⟨op S⟩).inv.toNatTrans.app z') ≫
      (F.mapComp (𝟙 S).op.toLoc l.op.toLoc).inv.toNatTrans.app z') ≫ 𝟙 _
  simp only [Functor.map_comp, Category.assoc, Category.comp_id]
  exact congrArg (fun r => t ≫ r) (Category.assoc _ _ _)

variable {S O : C} {X : Bool → C} {f : ∀ i, X i ⟶ S} [∀ i, Mono (f i)]
  {p : O ⟶ X false} {q : O ⟶ X true}
  (sq : IsPullback p q (f false) (f true))
  {J : GrothendieckTopology C} [F.IsStack J]
  (hf : Sieve.ofArrows X f ∈ J S)
  (x : ∀ i, F.obj (.mk (op (X i))))
  {w : F.obj (.mk (op O))}
  (b : w ⟶ (F.map p.op.toLoc).toFunctor.obj (x false))
  (c : w ⟶ (F.map q.op.toLoc).toFunctor.obj (x true))
  {z z' : F.obj (.mk (op S))}
  (t : ∀ i, x i ⟶ (F.map (f i).op.toLoc).toFunctor.obj z)
  (s : ∀ i, x i ⟶ (F.map (f i).op.toLoc).toFunctor.obj z')

set_option backward.isDefEq.respectTransparency false in
include hf in
/-- The chosen comparison on the common domain is the only compatibility
needed to interpolate the two pairs of local identifications. -/
theorem lift_map [∀ Y : C, IsGroupoid (F.obj (.mk (op Y)))]
    (ht : b ≫ (F.map p.op.toLoc).toFunctor.map (t false) ≫
      ((F.toDescentData f).obj z).hom (p ≫ f false) p q rfl sq.w.symm =
        c ≫ (F.map q.op.toLoc).toFunctor.map (t true))
    (hs : b ≫ (F.map p.op.toLoc).toFunctor.map (s false) ≫
      ((F.toDescentData f).obj z').hom (p ≫ f false) p q rfl sq.w.symm =
        c ≫ (F.map q.op.toLoc).toFunctor.map (s true)) :
    ∃! a : z ⟶ z', ∀ i, t i ≫ (F.map (f i).op.toLoc).toFunctor.map a = s i := by
  let d (i : Bool) := inv (t i) ≫ s i
  have hd : Matches sq (D := (F.toDescentData f).obj z)
      (E := (F.toDescentData f).obj z') d := by
    unfold Matches
    apply (cancel_epi ((F.map p.op.toLoc).toFunctor.map (t false))).mp
    apply (cancel_epi b).mp
    change b ≫ (F.map p.op.toLoc).toFunctor.map (t false) ≫
        (F.map p.op.toLoc).toFunctor.map (d false) ≫
        ((F.toDescentData f).obj z').hom (p ≫ f false) p q rfl sq.w.symm =
      b ≫ (F.map p.op.toLoc).toFunctor.map (t false) ≫
        ((F.toDescentData f).obj z).hom (p ≫ f false) p q rfl sq.w.symm ≫
          (F.map q.op.toLoc).toFunctor.map (d true)
    dsimp only [d]
    simp only [Functor.map_comp, Functor.map_inv, Category.assoc, IsIso.hom_inv_id_assoc, hs]
    have h := congrArg (fun u => u ≫ inv ((F.map q.op.toLoc).toFunctor.map (t true)) ≫
      (F.map q.op.toLoc).toFunctor.map (s true)) ht
    simp only [Category.assoc, IsIso.hom_inv_id_assoc] at h
    exact h.symm
  let m := comparison sq (D := (F.toDescentData f).obj z) (E := (F.toDescentData f).obj z') d hd
  have := F.isEquivalence_toDescentData f hf
  let a := (F.toDescentData f).preimage m
  have ha : (F.toDescentData f).map a = m := Functor.map_preimage _ _
  refine ⟨a, fun i => ?_, fun a' ha' => ?_⟩
  · have hi : (F.map (f i).op.toLoc).toFunctor.map a = inv (t i) ≫ s i :=
      congrArg (fun k => k.hom i) ha
    rw [hi, IsIso.hom_inv_id_assoc]
  · apply (F.toDescentData f).map_injective
    rw [ha]
    apply Pseudofunctor.DescentData.hom_ext
    intro i
    change (F.map (f i).op.toLoc).toFunctor.map a' = inv (t i) ≫ s i
    rw [← ha' i, IsIso.inv_hom_id_assoc]

end Wormholes.Source.Binary
