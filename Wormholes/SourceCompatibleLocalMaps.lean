module

public import Wormholes.SourceBinaryPushout

/-!
# Compatible maps from local 𝓧-manifolds

The overlap comparisons of a descent datum determine two maps
from every overlap in the total category. Equality on each pair
is exactly the compatibility condition for a morphism of descent
data. Effective descent therefore supplies a compatible family
of maps to an 𝓧-structure on the covered object.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.Indexed

open CategoryTheory Opposite

universe v u v' u' w
variable {C : Type u} [Category.{v} C]
  {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v',u'}}
  {ι : Type w} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S} (D : F.DescentData f)

abbrev patch (i : ι) : F.CoGrothendieck := .mk (X i) (D.obj i)

def Matches {Y : F.CoGrothendieck} (t : ∀ i, patch D i ⟶ Y) : Prop :=
  ∀ {O : C} (i j : ι) (p : O ⟶ X i) (q : O ⟶ X j) (e : p ≫ f i = q ≫ f j),
    Binary.leg (F := F) p (𝟙 ((F.map p.op.toLoc).toFunctor.obj (D.obj i))) ≫ t i =
      Binary.leg (F := F) q (D.hom (p ≫ f i) p q rfl e.symm) ≫ t j

theorem leg_square_iff (z : F.obj (.mk (op S)))
    (t : ∀ i, D.obj i ⟶ (F.map (f i).op.toLoc).toFunctor.obj z)
    {O : C} (i j : ι) (p : O ⟶ X i) (q : O ⟶ X j) (e : p ≫ f i = q ≫ f j) :
    Binary.leg (F := F) p (𝟙 ((F.map p.op.toLoc).toFunctor.obj (D.obj i))) ≫
      Binary.leg (F := F) (f i) (t i) =
    Binary.leg (F := F) q (D.hom (p ≫ f i) p q rfl e.symm) ≫
      Binary.leg (F := F) (f j) (t j) ↔
    (F.map p.op.toLoc).toFunctor.map (t i) ≫
        ((F.toDescentData f).obj z).hom (p ≫ f i) p q rfl e.symm =
      D.hom (p ≫ f i) p q rfl e.symm ≫ (F.map q.op.toLoc).toFunctor.map (t j) := by
  let w := (F.map p.op.toLoc).toFunctor.obj (D.obj i)
  let r := p ≫ f i
  have hr : q ≫ f j = r := e.symm
  let M := F.mapComp' (f j).op.toLoc q.op.toLoc r.op.toLoc (by rw [← hr]; rfl)
  erw [Binary.comp_over p (f i) r rfl w (D.obj i) z (𝟙 w) (t i),
    Binary.comp_over q (f j) r hr w (D.obj j) z (D.hom r p q rfl hr) (t j),
    (homOver_injective (F := F) (X := .mk O w) (Y := .mk S z) r).eq_iff]
  rw [← cancel_mono (M.hom.toNatTrans.app z)]
  simp only [Category.assoc, M, Cat.Hom.inv_hom_id_toNatTrans_app, Category.id_comp]
  erw [Category.comp_id]
  rfl

theorem matches_iff (z : F.obj (.mk (op S)))
    (t : ∀ i, D.obj i ⟶ (F.map (f i).op.toLoc).toFunctor.obj z) :
    Matches D (fun i => Binary.leg (F := F) (f i) (t i)) ↔
      ∃ m : D ⟶ (F.toDescentData f).obj z, ∀ i, m.hom i = t i := by
  constructor
  · intro h
    refine ⟨⟨t,?_⟩,fun _ => rfl⟩
    intro O r i j p q hp hq
    subst r
    exact (leg_square_iff D z t i j p q hq.symm).mp (h i j p q hq.symm)
  · rintro ⟨m,hm⟩ O i j p q e
    apply (leg_square_iff D z t i j p q e).mpr
    erw [← hm i,← hm j]
    exact m.comm (p ≫ f i) p q rfl e.symm

theorem effective {J : GrothendieckTopology C} [F.IsStack J]
    (hf : Sieve.ofArrows X f ∈ J S) :
    ∃ (z : F.obj (.mk (op S))) (t : ∀ i, patch D i ⟶ (.mk S z : F.CoGrothendieck)),
      (∀ i, (t i).base = f i) ∧ Matches D t := by
  have := F.isEquivalence_toDescentData f hf
  let z := (F.toDescentData f).objPreimage D
  let e : (F.toDescentData f).obj z ≅ D := (F.toDescentData f).objObjPreimageIso D
  let a (i : ι) : D.obj i ⟶ (F.map (f i).op.toLoc).toFunctor.obj z := e.inv.hom i
  exact ⟨z,fun i => Binary.leg (F := F) (f i) (a i),fun _ => rfl,
    (matches_iff D z a).mpr ⟨e.inv,fun _ => rfl⟩⟩

end Wormholes.Source.Indexed
