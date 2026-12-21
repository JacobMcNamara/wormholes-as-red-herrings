module

public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# Gluing two 𝓧-structures with a specified identification on the overlap

For a covering pair of monomorphisms the only datum on the intersection
is an isomorphism between the two restrictions. The other comparisons
and the whole cocycle condition follow. We keep the pullback isomorphisms
of the pseudofunctor, including those on identity maps.
-/

@[expose] public noncomputable section

namespace Wormholes.Source

open CategoryTheory Opposite CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

universe v u v' u'
variable {C : Type u} [Category.{v} C]
  {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}}

namespace Binary

private theorem pull_id {A W T : C} {s : W ⟶ A} {Z : F.obj (.mk (op A))}
    (g : T ⟶ W) (h : T ⟶ A) (e : g ≫ s = h) :
    pullHom (𝟙 ((F.map s.op.toLoc).toFunctor.obj Z)) g h h e e = 𝟙 _ := by
  simp [pullHom, ← Cat.Hom₂.comp_app]

private theorem pull_inv {A B W T : C} {s : W ⟶ A} {t : W ⟶ B}
    {Z : F.obj (.mk (op A))} {Y : F.obj (.mk (op B))}
    (b : (F.map s.op.toLoc).toFunctor.obj Z ≅ (F.map t.op.toLoc).toFunctor.obj Y)
    (g : T ⟶ W) (h : T ⟶ A) (k : T ⟶ B) (e : g ≫ s = h) (d : g ≫ t = k) :
    pullHom b.hom g h k e d ≫ pullHom b.inv g k h d e = 𝟙 _ := by
  simp [pullHom, ← reassoc_of% Cat.Hom₂.comp_app, ← Cat.Hom₂.comp_app,
    ← Functor.map_comp_assoc]

variable {S O : C} {X : Bool → C} {f : ∀ i, X i ⟶ S} [∀ i, Mono (f i)]
  {p : O ⟶ X false} {q : O ⟶ X true}
  (sq : IsPullback p q (f false) (f true))
  (x : ∀ i, F.obj (.mk (op (X i))))
  (a : (F.map p.op.toLoc).toFunctor.obj (x false) ≅
    (F.map q.op.toLoc).toFunctor.obj (x true))

/-- Pull the given comparison to an arbitrary common refinement. -/
def transition {Y : C} (i j : Bool) (l : Y ⟶ X i) (r : Y ⟶ X j)
    (e : l ≫ f i = r ≫ f j) :
    (F.map l.op.toLoc).toFunctor.obj (x i) ⟶ (F.map r.op.toLoc).toFunctor.obj (x j) := by
  cases i <;> cases j
  · exact eqToHom (by rw [(cancel_mono (f false)).mp e])
  · exact pullHom a.hom (sq.lift l r e) l r (sq.lift_fst ..) (sq.lift_snd ..)
  · exact pullHom a.inv (sq.lift r l e.symm) l r (sq.lift_snd ..) (sq.lift_fst ..)
  · exact eqToHom (by rw [(cancel_mono (f true)).mp e])

theorem same {Y : C} (i : Bool) (l : Y ⟶ X i) :
    transition sq x a i i l l rfl = 𝟙 _ := by
  cases i <;> rfl

theorem overlap :
    transition sq x a false true p q sq.w = a.hom := by
  have e : sq.lift p q sq.w = 𝟙 O := sq.hom_ext (by simp) (by simp)
  change pullHom a.hom (sq.lift p q sq.w) p q (sq.lift_fst ..) (sq.lift_snd ..) = _
  exact (show ∀ (k : O ⟶ O) (hl : k ≫ p = p) (hr : k ≫ q = q), k = 𝟙 O →
      pullHom a.hom k p q hl hr = a.hom from by
    rintro _ _ _ rfl
    exact pullHom_id _) _ _ _ e

private theorem from_left {Y : C} (l : Y ⟶ X false) (r : Y ⟶ X true)
    (e : l ≫ f false = r ≫ f true) (h : Y ⟶ O) (hl : h ≫ p = l) (hr : h ≫ q = r) :
    transition sq x a false true l r e = pullHom a.hom h l r hl hr := by
  obtain rfl : h = sq.lift l r e := sq.hom_ext (by simp [hl]) (by simp [hr])
  rfl

private theorem from_right {Y : C} (l : Y ⟶ X false) (r : Y ⟶ X true)
    (e : l ≫ f false = r ≫ f true) (h : Y ⟶ O) (hl : h ≫ p = l) (hr : h ≫ q = r) :
    transition sq x a true false r l e.symm = pullHom a.inv h r l hr hl := by
  obtain rfl : h = sq.lift l r e := sq.hom_ext (by simp [hl]) (by simp [hr])
  rfl

theorem restriction {Y T : C} (g : T ⟶ Y) (i j : Bool) (l : Y ⟶ X i) (r : Y ⟶ X j)
    (e : l ≫ f i = r ≫ f j) (l' : T ⟶ X i) (r' : T ⟶ X j)
    (e' : l' ≫ f i = r' ≫ f j) (hl : g ≫ l = l') (hr : g ≫ r = r') :
    pullHom (transition sq x a i j l r e) g l' r' hl hr =
      transition sq x a i j l' r' e' := by
  subst l' r'
  cases i <;> cases j
  · obtain rfl := (cancel_mono (f false)).mp e
    rw [same, same, pull_id]
  · rw [from_left sq x a l r e (sq.lift l r e) (sq.lift_fst ..) (sq.lift_snd ..),
      pullHom_pullHom]
    exact (from_left sq x a _ _ _ _ (by simp) (by simp)).symm
  · rw [from_right sq x a r l e.symm (sq.lift r l e.symm) (sq.lift_fst ..) (sq.lift_snd ..),
      pullHom_pullHom]
    exact (from_right sq x a _ _ e'.symm _ (by simp) (by simp)).symm
  · obtain rfl := (cancel_mono (f true)).mp e
    rw [same, same, pull_id]

theorem cocycle {Y : C} (i j k : Bool) (l : Y ⟶ X i) (r : Y ⟶ X j) (t : Y ⟶ X k)
    (e : l ≫ f i = r ≫ f j) (d : r ≫ f j = t ≫ f k) :
    transition sq x a i j l r e ≫ transition sq x a j k r t d =
      transition sq x a i k l t (e.trans d) := by
  by_cases hij : i = j
  · subst j
    obtain rfl := (cancel_mono (f i)).mp e
    rw [same, Category.id_comp]
  by_cases hjk : j = k
  · subst k
    obtain rfl := (cancel_mono (f j)).mp d
    rw [same, Category.comp_id]
  have hik : i = k := by cases i <;> cases j <;> cases k <;> simp_all
  subst k
  obtain rfl := (cancel_mono (f i)).mp (e.trans d)
  rw [same]
  cases i <;> cases j
  · contradiction
  · exact pull_inv a (sq.lift l r e) l r (sq.lift_fst ..) (sq.lift_snd ..)
  · exact pull_inv a.symm (sq.lift r l e.symm) l r (sq.lift_snd ..) (sq.lift_fst ..)
  · contradiction

/-- Descent on a binary cover needs no independent triple intersection datum. -/
def descent : F.DescentData f where
  obj := x
  hom _ _ i j l r hl hr := transition sq x a i j l r (hl.trans hr.symm)
  hom_self _ _ i l _ := same sq x a i l
  hom_comp _ _ i j k l r t hl hr ht :=
    cocycle sq x a i j k l r t (hl.trans hr.symm) (hr.trans ht.symm)
  pullHom_hom _ _ g _ _ _ i j l r hl hr l' r' el er :=
    restriction sq x a g i j l r (hl.trans hr.symm) l' r' _ el er

end Binary

end Wormholes.Source
