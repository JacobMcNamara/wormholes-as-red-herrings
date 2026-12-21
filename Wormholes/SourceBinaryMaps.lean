module

public import Wormholes.SourceBinaryDescent

/-!
# Gluing 𝓧-preserving local diffeomorphisms

For a pair of open subobjects the commutative square on their intersection
suffices for descent of morphisms. All the other comparison squares follow
by pulling it back or reversing it. This is the uniqueness and existence
statement for actual maps, retaining the chosen gluing isomorphism.
-/

@[expose] public noncomputable section

namespace Wormholes.Source

open CategoryTheory Opposite CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

universe v u v' u'
variable {C : Type u} [Category.{v} C]
  {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}}

namespace Binary

variable {S O : C} {X : Bool → C} {f : ∀ i, X i ⟶ S} [∀ i, Mono (f i)]
  {p : O ⟶ X false} {q : O ⟶ X true}
  (sq : IsPullback p q (f false) (f true))
  {D E : F.DescentData f} (b : ∀ i, D.obj i ⟶ E.obj i)

def Matches : Prop :=
  (F.map p.op.toLoc).toFunctor.map (b false) ≫ E.hom (p ≫ f false) p q rfl sq.w.symm =
    D.hom (p ≫ f false) p q rfl sq.w.symm ≫ (F.map q.op.toLoc).toFunctor.map (b true)

omit [∀ i, Mono (f i)] in
private theorem refine_square {i j : Bool} {l : O ⟶ X i} {r : O ⟶ X j}
    {u : O ⟶ S} {hl : l ≫ f i = u} {hr : r ≫ f j = u}
    (m : (F.map l.op.toLoc).toFunctor.map (b i) ≫ E.hom u l r hl hr =
      D.hom u l r hl hr ≫ (F.map r.op.toLoc).toFunctor.map (b j))
    {Y : C} (g : Y ⟶ O) (u' : Y ⟶ S) (v : Y ⟶ X i) (w : Y ⟶ X j)
    (hv : v ≫ f i = u') (hw : w ≫ f j = u') (ev : g ≫ l = v) (ew : g ≫ r = w) :
    (F.map v.op.toLoc).toFunctor.map (b i) ≫ E.hom u' v w hv hw =
      D.hom u' v w hv hw ≫ (F.map w.op.toLoc).toFunctor.map (b j) := by
  have hu : g ≫ u = u' := by rw [← hl, ← Category.assoc, ev, hv]
  rw [← E.pullHom_hom g u u' hu l r hl hr v w ev ew,
    ← D.pullHom_hom g u u' hu l r hl hr v w ev ew]
  simp only [pullHom, Category.assoc]
  rw [NatTrans.naturality_assoc, ← NatTrans.naturality]
  simp only [Cat.Hom.comp_toFunctor, Functor.comp_map, ← Functor.map_comp_assoc, m,
    Functor.map_comp]

theorem overlap_comm (h : Matches sq b) {Y : C} (u : Y ⟶ S) {i j : Bool}
    (l : Y ⟶ X i) (r : Y ⟶ X j) (hl : l ≫ f i = u) (hr : r ≫ f j = u) :
    (F.map l.op.toLoc).toFunctor.map (b i) ≫ E.hom u l r hl hr =
      D.hom u l r hl hr ≫ (F.map r.op.toLoc).toFunctor.map (b j) := by
  by_cases e : i = j
  · subst j
    obtain rfl := (cancel_mono (f i)).mp (hl.trans hr.symm)
    rw [E.hom_self _ _ hl, D.hom_self _ _ hl, Category.comp_id, Category.id_comp]
  cases i <;> cases j
  · contradiction
  · exact refine_square b (show _ from h) (sq.lift l r (hl.trans hr.symm)) u l r hl hr
      (sq.lift_fst ..) (sq.lift_snd ..)
  · have m := refine_square b (show _ from h) (sq.lift r l (hr.trans hl.symm)) u r l hr hl
      (sq.lift_fst ..) (sq.lift_snd ..)
    rw [← cancel_epi (D.hom u r l hr hl), ← Category.assoc, ← m,
      Category.assoc, E.hom_comp _ _ _ _ hr hl hr, E.hom_self _ _ hr, ← Category.assoc,
      D.hom_comp _ _ _ _ hr hl hr, D.hom_self _ _ hr,
      Category.id_comp, Category.comp_id]
  · contradiction

def comparison (h : Matches sq b) : D ⟶ E where
  hom := b
  comm _ u _ _ l r hl hr := overlap_comm sq b h u l r hl hr

end Binary

end Wormholes.Source
