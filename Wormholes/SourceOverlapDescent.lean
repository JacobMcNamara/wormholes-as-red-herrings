module

public import Wormholes.SourceOverlapTransition

/-!
# Cocycle and descent data of an overlap relation
-/

@[expose] public noncomputable section

namespace Wormholes.Source.Indexed

open CategoryTheory Opposite Pseudofunctor.CoGrothendieck
open Pseudofunctor.LocallyDiscreteOpToCat

universe u v v' u' w
variable {C : Type u} [Category.{v} C]
  {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v',u'}}
  {I : Type w} {S : C} {X : I → C} {f : ∀ i, X i ⟶ S}

namespace Overlap
variable {x : ∀ i, F.obj (.mk (op (X i)))} (d : Overlap (F := F) f x)
  {O : C} {i j k : I} (p : O ⟶ X i) (q : O ⟶ X j)

theorem vertical_leg {a b : F.obj (.mk (op O))}
    (u : a ⟶ b) (v : b ⟶ ((F.map p.op.toLoc).toFunctor.obj (x i))) :
    (ι F O).map u ≫ Binary.leg (F := F) p v = Binary.leg (F := F) p (u ≫ v) := by
  have h {z : F.obj (.mk (op O))} (w : z ⟶ ((F.map p.op.toLoc).toFunctor.obj (x i))) :
      Binary.leg (F := F) p w =
        (ι F O).map w ≫ cartesianLift (F := F) (x i) p :=
    homOver_factor (F := F) (X := .mk O z) (Y := .mk (X i) (x i)) p w
  erw [h v,h (u ≫ v),Functor.map_comp,Category.assoc]

theorem related_over {a : F.obj (.mk (op O))} (u : a ⟶ ((F.map p.op.toLoc).toFunctor.obj (x i))) (h : p ≫ f i = q ≫ f j) :
    d.rel i j (Binary.leg p u) (Binary.leg q (u ≫ d.comparison p q h)) := by
  have he := d.pre (d.related p q h) ((ι F O).map u)
  erw [vertical_leg,Category.comp_id,vertical_leg] at he
  exact he

theorem comparison_comp (r : O ⟶ X k) (h : p ≫ f i = q ≫ f j) (e : q ≫ f j = r ≫ f k) :
    d.comparison p q h ≫ d.comparison q r e = d.comparison p r (h.trans e) :=
  (d.exists_comparison p r (h.trans e)).choose_spec.2 _
    (d.trans (d.related p q h) (d.related_over q r _ e))

def descent : F.DescentData f where
  obj := x
  hom _ _ _ _ p q hp hq := d.comparison p q (hp.trans hq.symm)
  hom_self _ _ _ p _ := d.comparison_id p
  hom_comp _ _ _ _ _ p q r hp hq hr :=
    d.comparison_comp p q r (hp.trans hq.symm) (hq.trans hr.symm)
  pullHom_hom _ _ g _ _ _ _ _ p q hp hq p' q' ep eq :=
    d.comparison_pull p q (hp.trans hq.symm) g p' q' ep eq _

theorem agrees_iff {T : F.CoGrothendieck} (t : ∀ i, piece (F := F) x i ⟶ T) :
    d.Agrees t ↔ Matches d.descent t := by
  constructor
  · intro h O i j p q e
    exact h i j _ _ (d.related p q e)
  · intro h Y i j a b ha
    have e := d.base ha
    have he := h i j a.base b.base e
    let v := (ι F Y.base).map a.fiber
    let l := Binary.leg (F := F) a.base (𝟙 ((F.map a.base.op.toLoc).toFunctor.obj (x i)))
    let r := Binary.leg (F := F) b.base (d.comparison a.base b.base e)
    have hl : v ≫ l = a := by
      refine (vertical_leg (F := F) (x := x) (i := i) a.base a.fiber (𝟙 _)).trans ?_
      rw [Category.comp_id]
      rfl
    have hr : v ≫ r = b :=
      (vertical_leg (F := F) (x := x) (i := j) b.base a.fiber _).trans
        (d.unique (d.related_over a.base b.base a.fiber e) ha rfl)
    exact (congrArg (fun z => z ≫ t i) hl.symm).trans
      ((Category.assoc v l (t i)).trans ((congrArg (fun z => v ≫ z) he).trans
        ((Category.assoc v r (t j)).symm.trans (congrArg (fun z => z ≫ t j) hr))))

end Overlap
end Wormholes.Source.Indexed
