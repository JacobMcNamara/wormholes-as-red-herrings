module

public import Wormholes.SourceBinaryDescent
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Wormholes.SourceTotal

/-!
# A commuting square in the total category by descent

The two arrows out of the overlap determine a comparison between
the restricted objects. Effective descent supplies the object on the
union. Compatibility of the descent isomorphism on the overlap gives
commutativity of the resulting square in the total category.
-/

@[expose] public noncomputable section

namespace Wormholes.Source.Binary

open CategoryTheory Opposite

universe v u v' u'
variable {C : Type u} [Category.{v} C]
  {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}}

/-- Express the composite over any specified representative of its base
map, keeping the composition isomorphism of the pseudofunctor. -/
theorem comp_over {O A S : C} (p : O ⟶ A) (f : A ⟶ S) (r : O ⟶ S) (h : p ≫ f = r)
    (w : F.obj (.mk (op O))) (x : F.obj (.mk (op A))) (z : F.obj (.mk (op S)))
    (b : w ⟶ (F.map p.op.toLoc).toFunctor.obj x)
    (t : x ⟶ (F.map f.op.toLoc).toFunctor.obj z) :
    homOver (F := F) (X := .mk O w) (Y := .mk A x) p b ≫
      homOver (F := F) (X := .mk A x) (Y := .mk S z) f t =
    homOver (F := F) (X := .mk O w) (Y := .mk S z) r
      (b ≫ (F.map p.op.toLoc).toFunctor.map t ≫
        (F.mapComp' f.op.toLoc p.op.toLoc r.op.toLoc (by rw [← h]; rfl)).inv.toNatTrans.app z) := by
  subst r
  erw [F.mapComp'_eq_mapComp]
  rfl

variable {S O : C} {X : Bool → C} {f : ∀ i, X i ⟶ S}
  {p : O ⟶ X false} {q : O ⟶ X true}

/-- Equality of the composites in the total category is equivalent to
compatibility in the fiber over the overlap. This applies also to a
pair of maps out of the pieces whose base square is only commutative. -/
theorem square_iff_of_eq (h : p ≫ f false = q ≫ f true)
    (x : ∀ i, F.obj (.mk (op (X i)))) (w : F.obj (.mk (op O)))
    (b : w ⟶ (F.map p.op.toLoc).toFunctor.obj (x false))
    (c : w ⟶ (F.map q.op.toLoc).toFunctor.obj (x true))
    (z : F.obj (.mk (op S))) (t : ∀ i, x i ⟶ (F.map (f i).op.toLoc).toFunctor.obj z) :
    homOver (F := F) (X := .mk O w) (Y := .mk (X false) (x false)) p b ≫
      homOver (F := F) (X := .mk (X false) (x false)) (Y := .mk S z) (f false) (t false) =
    homOver (F := F) (X := .mk O w) (Y := .mk (X true) (x true)) q c ≫
      homOver (F := F) (X := .mk (X true) (x true)) (Y := .mk S z) (f true) (t true) ↔
    b ≫ (F.map p.op.toLoc).toFunctor.map (t false) ≫
      ((F.toDescentData f).obj z).hom (p ≫ f false) p q rfl h.symm =
      c ≫ (F.map q.op.toLoc).toFunctor.map (t true) := by
  let r := p ≫ f false
  have hr : q ≫ f true = r := h.symm
  let M := F.mapComp' (f true).op.toLoc q.op.toLoc r.op.toLoc (by rw [← hr]; rfl)
  rw [comp_over p (f false) r rfl w (x false) z b (t false),
    comp_over q (f true) r hr w (x true) z c (t true),
    (homOver_injective (F := F) (X := .mk O w) (Y := .mk S z) r).eq_iff]
  rw [← cancel_mono (M.hom.toNatTrans.app z)]
  simp only [Category.assoc, M, Cat.Hom.inv_hom_id_toNatTrans_app]
  erw [Category.comp_id]
  rfl

theorem square_iff (sq : IsPullback p q (f false) (f true))
    (x : ∀ i, F.obj (.mk (op (X i)))) (w : F.obj (.mk (op O)))
    (b : w ⟶ (F.map p.op.toLoc).toFunctor.obj (x false))
    (c : w ⟶ (F.map q.op.toLoc).toFunctor.obj (x true))
    (z : F.obj (.mk (op S))) (t : ∀ i, x i ⟶ (F.map (f i).op.toLoc).toFunctor.obj z) :
    homOver (F := F) (X := .mk O w) (Y := .mk (X false) (x false)) p b ≫
      homOver (F := F) (X := .mk (X false) (x false)) (Y := .mk S z) (f false) (t false) =
    homOver (F := F) (X := .mk O w) (Y := .mk (X true) (x true)) q c ≫
      homOver (F := F) (X := .mk (X true) (x true)) (Y := .mk S z) (f true) (t true) ↔
    b ≫ (F.map p.op.toLoc).toFunctor.map (t false) ≫
      ((F.toDescentData f).obj z).hom (p ≫ f false) p q rfl sq.w.symm =
      c ≫ (F.map q.op.toLoc).toFunctor.map (t true) :=
  square_iff_of_eq (f := f) sq.w x w b c z t

variable [∀ i, Mono (f i)] {J : GrothendieckTopology C} [F.IsStack J]
  [∀ S : C, IsGroupoid (F.obj (.mk (op S)))]

theorem glued_square (sq : IsPullback p q (f false) (f true))
    (hf : Sieve.ofArrows X f ∈ J S)
    (x : ∀ i, F.obj (.mk (op (X i)))) (w : F.obj (.mk (op O)))
    (b : w ⟶ (F.map p.op.toLoc).toFunctor.obj (x false))
    (c : w ⟶ (F.map q.op.toLoc).toFunctor.obj (x true)) :
    ∃ (z : F.obj (.mk (op S))) (t : ∀ i, x i ⟶ (F.map (f i).op.toLoc).toFunctor.obj z),
      homOver (F := F) (X := .mk O w) (Y := .mk (X false) (x false)) p b ≫
        homOver (F := F) (X := .mk (X false) (x false)) (Y := .mk S z) (f false) (t false) =
      homOver (F := F) (X := .mk O w) (Y := .mk (X true) (x true)) q c ≫
        homOver (F := F) (X := .mk (X true) (x true)) (Y := .mk S z) (f true) (t true) := by
  let a := (asIso b).symm ≪≫ asIso c
  let d := descent sq x a
  have := F.isEquivalence_toDescentData f hf
  let z := (F.toDescentData f).objPreimage d
  let e : (F.toDescentData f).obj z ≅ d := (F.toDescentData f).objObjPreimageIso d
  let t (i : Bool) : x i ⟶ (F.map (f i).op.toLoc).toFunctor.obj z := e.inv.hom i
  refine ⟨z,t,(square_iff sq x w b c z t).mpr ?_⟩
  let r := p ≫ f false
  have hr : q ≫ f true = r := sq.w.symm
  have he := e.inv.comm (i₁ := false) (i₂ := true) r p q rfl hr
  change (F.map p.op.toLoc).toFunctor.map (t false) ≫
      ((F.toDescentData f).obj z).hom (p ≫ f false) p q rfl sq.w.symm =
    transition sq x a false true p q sq.w ≫ (F.map q.op.toLoc).toFunctor.map (t true) at he
  rw [he, overlap]
  simp [a]
  erw [IsIso.hom_inv_id_assoc]

end Wormholes.Source.Binary
