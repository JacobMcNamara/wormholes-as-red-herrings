module

public import Wormholes.SourceFullDescent
import all Wormholes.SourceVertical
import all Wormholes.SourceBinaryPushout

/-!
# Comparisons over covering squares

A comparison of the pieces of a homotopy gluing extends to the union.
When the pieces are disjoint there is also uniqueness. Keeping these two
statements separate avoids assuming that path classes form a stack.
-/

@[expose] public noncomputable section

namespace Wormholes.Source

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pseudofunctor.CoGrothendieck

universe u v u' v'

variable {C : Type u} [Category.{v} C]

/-- The maps out of the square exist, with no uniqueness assertion. -/
structure WeakPushout {D L R M : C} (f : D ⟶ L) (g : D ⟶ R) (i : L ⟶ M) (j : R ⟶ M) :
    Prop where
  commutes : f ≫ i = g ≫ j
  exists_desc : ∀ {T : C} (l : L ⟶ T) (r : R ⟶ T), f ≫ l = g ≫ r →
    ∃ a : M ⟶ T, i ≫ a = l ∧ j ≫ a = r

theorem WeakPushout.of_isPushout {D L R M : C} {f : D ⟶ L} {g : D ⟶ R} {i : L ⟶ M}
    {j : R ⟶ M} (h : IsPushout f g i j) : WeakPushout f g i j :=
  ⟨h.w,fun l r e => h.exists_desc l r e⟩

variable {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v',u'}}
  {D L R M T : F.CoGrothendieck}

/-- Descent of vertical morphisms, with uniqueness conditional on P. -/
def VerticalExtension (P : Prop) (f : D ⟶ L) (g : D ⟶ R) (i : L ⟶ M) (j : R ⟶ M) : Prop :=
  ∀ (w : F.obj (.mk (op M.base))) (l : L ⟶ (ι F M.base).obj w)
    (r : R ⟶ (ι F M.base).obj w), l.base = i.base → r.base = j.base →
    f ≫ l = g ≫ r → ∃ a : M.fiber ⟶ w,
      (i ≫ (ι F M.base).map a = l ∧ j ≫ (ι F M.base).map a = r) ∧
      (P → ∀ b : M.fiber ⟶ w,
        i ≫ (ι F M.base).map b = l ∧ j ≫ (ι F M.base).map b = r → b = a)

variable {f : D ⟶ L} {g : D ⟶ R} {i : L ⟶ M} {j : R ⟶ M}

theorem VerticalExtension.desc {P : Prop} (v : VerticalExtension P f g i j)
    (h : IsPushout f.base g.base i.base j.base)
    (l : L ⟶ T) (r : R ⟶ T) (e : f ≫ l = g ≫ r) :
    ∃ a : M ⟶ T, (i ≫ a = l ∧ j ≫ a = r) ∧ (P → ∀ b : M ⟶ T, i ≫ b = l ∧ j ≫ b = r → b = a) := by
  have eb : f.base ≫ l.base = g.base ≫ r.base := congrArg Hom.base e
  obtain ⟨p,hl,hr⟩ := h.exists_desc l.base r.base eb
  let w := (F.map p.op.toLoc).toFunctor.obj T.fiber
  let Z := (ι F M.base).obj w
  let q : Z ⟶ T := cartesianLift (F := F) T.fiber p
  have hq : Functor.IsStronglyCartesian (forget F) q.base q :=
    isStronglyCartesian_homCartesianLift (F := F) T.fiber p
  obtain ⟨l',hl',el⟩ := cartesian_desc q hq i.base l hl
  obtain ⟨r',hr',er⟩ := cartesian_desc q hq j.base r hr
  have e' : f ≫ l' = g ≫ r' := by
    apply cartesian_cancel q hq
    · change f.base ≫ l'.base = g.base ≫ r'.base
      rw [hl',hr']
      exact h.w
    · rw [Category.assoc, Category.assoc, el, er, e]
  obtain ⟨a,⟨al,ar⟩,uniq⟩ := v w l' r' hl' hr' e'
  refine ⟨(ι F M.base).map a ≫ q, ⟨?_,?_⟩, ?_⟩
  · erw [← Category.assoc, al, el]
  · erw [← Category.assoc, ar, er]
  rintro hp z ⟨zl,zr⟩
  have hz : z.base = p := h.hom_ext ((congrArg Hom.base zl).trans hl.symm)
    ((congrArg Hom.base zr).trans hr.symm)
  obtain ⟨b,hb⟩ := (homOverEquiv (X := M) (Y := T) p).surjective ⟨z,hz⟩
  have bz : (ι F M.base).map b ≫ q = z :=
    (homOver_factor (X := M) (Y := T) p b).symm.trans (congrArg Subtype.val hb)
  have ba : b = a := by
    apply uniq hp
    constructor
    · apply cartesian_cancel q hq
      · change i.base ≫ 𝟙 M.base = l'.base
        rw [Category.comp_id, hl']
      · erw [Category.assoc, bz, zl, el]
    · apply cartesian_cancel q hq
      · change j.base ≫ 𝟙 M.base = r'.base
        rw [Category.comp_id, hr']
      · erw [Category.assoc, bz, zr, er]
  rw [← bz, ba]
  rfl

namespace FullDescent

open Binary

variable {J : GrothendieckTopology C} [FullDescent F J]
  [∀ Y : C, IsGroupoid (F.obj (.mk (op Y)))]
  {S O : C} {X : Bool → C} {f : ∀ i, X i ⟶ S} [∀ i, Mono (f i)]
  {p : O ⟶ X false} {q : O ⟶ X true}
  (sq : IsPullback p q (f false) (f true)) (hf : Sieve.ofArrows X f ∈ J S)
  (x : ∀ i, F.obj (.mk (op (X i)))) (w : F.obj (.mk (op O)))
  (b : w ⟶ (F.map p.op.toLoc).toFunctor.obj (x false))
  (c : w ⟶ (F.map q.op.toLoc).toFunctor.obj (x true))

set_option backward.isDefEq.respectTransparency false in
include sq hf in
theorem extension (z : F.obj (.mk (op S)))
    (t : ∀ i, x i ⟶ (F.map (f i).op.toLoc).toFunctor.obj z)
    (e : leg p b ≫ leg (f false) (t false) = leg q c ≫ leg (f true) (t true)) :
    VerticalExtension ((⊥ : Sieve O) ∈ J O) (leg p b) (leg q c) (leg (f false) (t false)) (leg (f true)
      (t true)) := by
  intro z' l r hl hr h
  obtain ⟨l', rfl⟩ := over_exists (f false) l hl
  obtain ⟨r', rfl⟩ := over_exists (f true) r hr
  let s : ∀ i, x i ⟶ (F.map (f i).op.toLoc).toFunctor.obj z' :=
    fun i => Bool.rec l' r' i
  have ht := (square_iff sq x w b c z t).mp e
  have hs := (square_iff sq x w b c z' s).mp h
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
  obtain ⟨a,ha⟩ := full sq hf d hd
  have al : ∀ i, t i ≫ (F.map (f i).op.toLoc).toFunctor.map a = s i := fun i => by
    rw [ha,show d i = inv (t i) ≫ s i from rfl,IsIso.hom_inv_id_assoc]
  refine ⟨a, ⟨(post_iff _ _ l' a).mpr (al false), (post_iff _ _ r' a).mpr (al true)⟩, ?_⟩
  rintro ho a' ⟨hl',hr'⟩
  apply disjoint (F := F) sq hf ho
  intro k
  apply (cancel_epi (t k)).mp
  rw [al]
  cases k
  · exact (post_iff _ _ l' a').mp hl'
  · exact (post_iff _ _ r' a').mp hr'

include sq hf in
theorem glued_disjoint (ho : (⊥ : Sieve O) ∈ J O)
    (po : IsPushout p q (f false) (f true)) :
    ∃ (z : F.obj (.mk (op S))) (t : ∀ i, x i ⟶ (F.map (f i).op.toLoc).toFunctor.obj z),
      IsPushout (leg p b) (leg q c) (leg (f false) (t false)) (leg (f true) (t true)) := by
  obtain ⟨z,t,e⟩ := glued_square sq hf x w b c
  refine ⟨z,t,pushout_of_vertical po e ?_⟩
  intro z' l r hl hr h
  obtain ⟨a,ha,hu⟩ := extension sq hf x w b c z t e z' l r hl hr h
  exact ⟨a,ha,hu ho⟩

variable {D L R M : F.CoGrothendieck} {f : D ⟶ L} {g : D ⟶ R} {i : L ⟶ M} {j : R ⟶ M}
  [Mono i.base] [Mono j.base]

theorem existing_extension (e : f ≫ i = g ≫ j)
    (sq : IsPullback f.base g.base i.base j.base)
    (h : pairSieve i.base j.base ∈ J M.base) : VerticalExtension ((⊥ : Sieve D.base) ∈ J D.base) f g i j := by
  let X (b : Bool) : C := Bool.rec L.base R.base b
  let a : ∀ b, X b ⟶ M.base := fun b => Bool.rec i.base j.base b
  have ha : ∀ b, Mono (a b) := by
    rintro (_|_)
    · exact inferInstanceAs (Mono i.base)
    · exact inferInstanceAs (Mono j.base)
  let x : ∀ b, F.obj (.mk (op (X b))) := fun b => Bool.rec L.fiber R.fiber b
  let t : ∀ b, x b ⟶ (F.map (a b).op.toLoc).toFunctor.obj M.fiber :=
    fun b => Bool.rec i.fiber j.fiber b
  exact @extension C _ F J _ _ M.base D.base X a ha f.base g.base
    sq h x D.fiber f.fiber g.fiber M.fiber t e


theorem existing_weak (e : f ≫ i = g ≫ j)
    (sq : IsPullback f.base g.base i.base j.base)
    (po : IsPushout f.base g.base i.base j.base)
    (h : pairSieve i.base j.base ∈ J M.base) : WeakPushout f g i j := by
  refine ⟨e,fun l r elr => ?_⟩
  obtain ⟨a,ha,-⟩ := (existing_extension e sq h).desc po l r elr
  exact ⟨a,ha⟩

theorem existing_disjoint (e : f ≫ i = g ≫ j)
    (sq : IsPullback f.base g.base i.base j.base)
    (po : IsPushout f.base g.base i.base j.base)
    (h : pairSieve i.base j.base ∈ J M.base)
    (ho : (⊥ : Sieve D.base) ∈ J D.base) : IsPushout f g i j := by
  apply pushout_of_vertical po e
  intro z l r hl hr h'
  obtain ⟨a,ha,hu⟩ := existing_extension e sq h z l r hl hr h'
  exact ⟨a,ha,hu ho⟩

end FullDescent
end Wormholes.Source
