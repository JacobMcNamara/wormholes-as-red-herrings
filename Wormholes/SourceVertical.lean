module

public import Wormholes.SourceTotal
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# Lifting a pushout by descent in the fiber

Given a pushout on the base, a comparison to an arbitrary total object
has a uniquely determined base map. Its Cartesian lift pulls the target
back to the fiber of the pushout. In that fiber it suffices to glue maps
over the two fixed inclusions.
-/

@[expose] public noncomputable section

namespace Wormholes.Source

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pseudofunctor.CoGrothendieck

universe u v u' v'

variable {C : Type u} [Category.{v} C] {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v',u'}}
  {D L R M A Z T : F.CoGrothendieck}

/-- Descent against targets in the single fiber over the proposed pushout.
The comparison from the pushout is a morphism of that fiber. -/
def VerticalDescent (f : D ⟶ L) (g : D ⟶ R) (i : L ⟶ M) (j : R ⟶ M) : Prop :=
  ∀ (w : F.obj (.mk (op M.base))) (l : L ⟶ (ι F M.base).obj w)
    (r : R ⟶ (ι F M.base).obj w), l.base = i.base → r.base = j.base →
    f ≫ l = g ≫ r → ∃! a : M.fiber ⟶ w,
      i ≫ (ι F M.base).map a = l ∧ j ≫ (ι F M.base).map a = r

private theorem cartesian_desc (q : Z ⟶ T)
    (hq : Functor.IsStronglyCartesian (forget F) q.base q)
    (b : A.base ⟶ Z.base) (l : A ⟶ T) (e : b ≫ q.base = l.base) :
    ∃ l' : A ⟶ Z, l'.base = b ∧ l' ≫ q = l := by
  have : Functor.IsHomLift (forget F) l.base l := Functor.IsHomLift.map l
  obtain ⟨l',⟨hl,he⟩,_⟩ := Functor.IsStronglyCartesian.universal_property
    (forget F) q.base q b l.base e.symm l
  exact ⟨l',(@IsHomLift.eq_of_isHomLift _ _ _ _ (forget F) A Z b l' hl).symm,he⟩

private theorem cartesian_cancel (q : Z ⟶ T)
    (hq : Functor.IsStronglyCartesian (forget F) q.base q)
    {a b : A ⟶ Z} (h : a.base = b.base) (e : a ≫ q = b ≫ q) : a = b := by
  have : Functor.IsHomLift (forget F) a.base a := Functor.IsHomLift.map (p := forget F) a
  have : Functor.IsHomLift (forget F) a.base b := by
    rw [h]
    exact Functor.IsHomLift.map (p := forget F) b
  exact Functor.IsStronglyCartesian.ext (forget F) q.base q a.base e

variable {f : D ⟶ L} {g : D ⟶ R} {i : L ⟶ M} {j : R ⟶ M}

theorem VerticalDescent.desc (v : VerticalDescent f g i j)
    (h : IsPushout f.base g.base i.base j.base)
    (l : L ⟶ T) (r : R ⟶ T) (e : f ≫ l = g ≫ r) :
    ∃! a : M ⟶ T, i ≫ a = l ∧ j ≫ a = r := by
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
  rintro z ⟨zl,zr⟩
  have hz : z.base = p := h.hom_ext ((congrArg Hom.base zl).trans hl.symm)
    ((congrArg Hom.base zr).trans hr.symm)
  obtain ⟨b,hb⟩ := (homOverEquiv (X := M) (Y := T) p).surjective ⟨z,hz⟩
  have bz : (ι F M.base).map b ≫ q = z :=
    (homOver_factor (X := M) (Y := T) p b).symm.trans (congrArg Subtype.val hb)
  have ba : b = a := by
    apply uniq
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

theorem pushout_of_vertical (h : IsPushout f.base g.base i.base j.base)
    (e : f ≫ i = g ≫ j) (v : VerticalDescent f g i j) : IsPushout f g i j := by
  let t (s : PushoutCocone f g) := v.desc h s.inl s.inr s.condition
  exact IsPushout.of_isColimit (PushoutCocone.IsColimit.mk e
    (fun s => (t s).choose) (fun s => (t s).choose_spec.1.1)
    (fun s => (t s).choose_spec.1.2) (fun s m p q => (t s).choose_spec.2 m ⟨p,q⟩))

end Wormholes.Source
