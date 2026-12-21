module

public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Sites.Descent.IsStack

/-!
# Changes of an object in a split presheaf of groupoids

A change of `x` is a morphism with source `x` and varying target. When
the fibers are groupoids these are changes of representative by specified
isomorphisms. The flabbiness condition below asks for compatible changes
of a fixed object on a partial domain to extend. It is a condition on
the source map of the groupoid, before any stack condition.

Pullback is split here. We relate equality of restricted changes to the
comparison isomorphisms in the associated pseudofunctor, so that the
descent theorem can use Mathlib's general descent data.
-/

@[expose] public section

namespace Wormholes.Source

open CategoryTheory Opposite Pseudofunctor Pseudofunctor.LocallyDiscreteOpToCat

universe t u v u' v'

namespace Change

variable {A B : Cat.{v',u'}} {x y z : A}

/-- The target varies together with its identification with the source. -/
abbrev From {A : Cat.{v',u'}} (x : A) := Σ y : A, x ⟶ y

def pre (f : x ⟶ y) (s : From y) : From x := ⟨s.1,f ≫ s.2⟩

def map (F : A ⟶ B) (s : From x) : From (F.toFunctor.obj x) :=
  ⟨_,F.toFunctor.map s.2⟩

@[simp] theorem pre_id (s : From x) : pre (𝟙 _) s = s := by
  simp [pre]

theorem pre_pre (f : x ⟶ y) (g : y ⟶ z) (s : From z) :
    pre f (pre g s) = pre (f ≫ g) s := by
  simp [pre,Category.assoc]

theorem map_pre (F : A ⟶ B) (f : x ⟶ y) (s : From y) :
    map F (pre f s) = pre (F.toFunctor.map f) (map F s) := by
  simp [map,pre]

private theorem map_congr {F otherFunctor : A ⟶ B} (e : F = otherFunctor) (s : From x) :
    map otherFunctor s = pre ((eqToIso e).inv.toNatTrans.app x) (map F s) := by
  subst otherFunctor
  exact (pre_id _).symm

theorem pre_eqToHom {a b : A} (e : a = b) (f : x ⟶ a) :
    (⟨b, f ≫ eqToHom e⟩ : From x) = ⟨a,f⟩ := by
  subst b
  simp

theorem eq_of_pre {a b : A} {f : x ⟶ a} {g : y ⟶ b} {h : x ⟶ y}
    (he : (⟨a,f⟩ : From x) = pre h ⟨b,g⟩) (e : a = b) : f ≫ eqToHom e = h ≫ g := by
  subst b
  simpa [pre] using he

variable {C : Type u} [Category.{v} C] (F : Cᵒᵖ ⥤ Cat.{v',u'})

local notation "pseudofunctor" => F.toPseudofunctor'
local notation "R" f:arg => F.map (Quiver.Hom.op f)
local notation "M" f:arg => Cat.Hom.toFunctor (R f)

theorem restrict_restrict {X Y Z : C} (f : Y ⟶ X) (g : Z ⟶ Y)
    (gf : Z ⟶ X) (e : g ≫ f = gf) {x : F.obj (op X)} (s : From x) :
    map (R g) (map (R f) s) =
      pre (((pseudofunctor).mapComp' f.op.toLoc g.op.toLoc gf.op.toLoc
        (by rw [← Quiver.Hom.comp_toLoc,← op_comp,e])).inv.toNatTrans.app x) (map (R gf) s) := by
  subst gf
  erw [(pseudofunctor).mapComp'_eq_mapComp f.op.toLoc g.op.toLoc]
  exact map_congr (F.map_comp f.op g.op) s

/-- Stability of a change of representative under a further restriction. -/
theorem restrict_pre {X Y Z T : C} {x : F.obj (op X)} {y : F.obj (op Y)}
    {f : Z ⟶ X} {g : Z ⟶ Y} (φ : (M f).obj x ⟶ (M g).obj y)
    (s : From y) (a : T ⟶ Z) (af : T ⟶ X) (ag : T ⟶ Y)
    (hf : a ≫ f = af) (hg : a ≫ g = ag) :
    map (R a) (pre φ (map (R g) s)) =
      pre (((pseudofunctor).mapComp' f.op.toLoc a.op.toLoc af.op.toLoc
        (by rw [← Quiver.Hom.comp_toLoc,← op_comp,hf])).inv.toNatTrans.app x)
        (pre (pullHom (F := pseudofunctor) (M₁ := x) (M₂ := y) (f₁ := f) (f₂ := g) φ a af ag hf hg)
          (map (R ag) s)) := by
  erw [map_pre, restrict_restrict _ g a ag hg, pre_pre, pre_pre]
  unfold pullHom
  erw [← reassoc_of% Cat.Hom₂.comp_app, Iso.inv_hom_id, Cat.Hom₂.id_app, Category.id_comp]
  rfl

/-- Flabbiness of the source map, expressed on arbitrary families of
arrows. The family need not cover. The condition only concerns changes
of an already given object, with literal compatibility on intersections. -/
def Flabby : Prop :=
  ∀ {S : C} (x : F.obj (op S)) {ι : Type t} {X : ι → C} (f : ∀ i, X i ⟶ S)
    (s : ∀ i, From ((M (f i)).obj x)),
    (∀ ⦃W : C⦄ (q : W ⟶ S) ⦃i j : ι⦄ (a : W ⟶ X i) (b : W ⟶ X j)
      (ha : a ≫ f i = q) (hb : b ≫ f j = q),
      map (R a) (s i) = pre
        ((DescentData.ofObj (F := pseudofunctor) (f := f) x).hom q a b ha hb) (map (R b) (s j))) →
    ∃ t : From x, ∀ i, map (R (f i)) t = s i

end Change

end Wormholes.Source
