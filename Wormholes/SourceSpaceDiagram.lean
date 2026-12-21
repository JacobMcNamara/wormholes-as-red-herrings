module

public import Wormholes.SourcePathSquare
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Category.Cat

/-!
# Restriction maps on the spaces 𝓧(M)

We use only the first three dimensions of a homotopy coherent diagram
of spaces. Even the coherence of the compositors is needed only after
evaluation at a point. Identity and composition are equipped with
homotopies. No strictification of a diagram or choice of a small
equivalent groupoid is involved.
-/

@[expose] public noncomputable section

namespace Wormholes.Source

open CategoryTheory PathDescent
open scoped unitInterval

universe u v w
variable {C : Type u} [Category.{v} C]

/-- The low-dimensional data of a diagram of spaces. Apply to the
opposite of the smooth site. A value can have arbitrary homotopy groups. -/
structure SpaceDiagram (C : Type u) [Category.{v} C] where
  obj : C → TopCat.{w}
  map : ∀ {A B : C}, (A ⟶ B) → C(obj A, obj B)
  unit : ∀ A : C, (map (𝟙 A)).Homotopy (.id _)
  comp : ∀ {A B D : C} (f : A ⟶ B) (g : B ⟶ D), (map (f ≫ g)).Homotopy ((map g).comp (map f))
  left : ∀ {A B : C} (f : A ⟶ B) (x : obj A),
    (((comp (𝟙 A) f).evalAt x).trans (((unit A).evalAt x).map (map f).continuous)).Homotopic
      ((Path.refl (map f x)).cast (congrArg (fun h => map h x) (Category.id_comp f)) rfl)
  right : ∀ {A B : C} (f : A ⟶ B) (x : obj A),
    (((comp f (𝟙 B)).evalAt x).trans ((unit B).evalAt (map f x))).Homotopic
      ((Path.refl (map f x)).cast (congrArg (fun h => map h x) (Category.comp_id f)) rfl)
  triple : ∀ {A B D E : C} (f : A ⟶ B) (g : B ⟶ D) (h : D ⟶ E) (x : obj A),
    (((comp (f ≫ g) h).evalAt x).trans (((comp f g).evalAt x).map (map h).continuous)).Homotopic
      ((((comp f (g ≫ h)).evalAt x).trans ((comp g h).evalAt (map f x))).cast
        (congrArg (fun k => map k x) (Category.assoc f g h)) rfl)

namespace SpaceDiagram

local notation "Π₁" => FundamentalGroupoid.map
local notation "at₀" => FundamentalGroupoid.mk

variable (F : SpaceDiagram.{u,v,w} C)

abbrev cat (a : LocallyDiscrete C) : Cat.{w,w} := Cat.of (FundamentalGroupoid (F.obj a.as))

abbrev functor {a b : LocallyDiscrete C} (f : a ⟶ b) : F.cat a ⟶ F.cat b :=
  (Π₁ (F.map f.as)).toCatHom

def pathIso {Y : Type w} [TopologicalSpace Y] {x y : Y} (p : Path x y) :
    at₀ x ≅ at₀ y where
  hom := arrow p
  inv := Groupoid.inv (arrow p)
  hom_inv_id := Groupoid.comp_inv _
  inv_hom_id := Groupoid.inv_comp _

def identity (a : LocallyDiscrete C) : F.functor (𝟙 a) ≅ 𝟙 (F.cat a) :=
  Cat.Hom.isoMk (NatIso.ofComponents
    (fun x => pathIso ((F.unit a.as).evalAt x.as)) (by
      intro x y p
      have h := (FundamentalGroupoidFunctor.homotopicMapsNatIso (F.unit a.as)).naturality p
      obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
      exact h))

def compositor {a b c : LocallyDiscrete C} (f : a ⟶ b) (g : b ⟶ c) :
    F.functor (f ≫ g) ≅ F.functor f ≫ F.functor g :=
  Cat.Hom.isoMk (NatIso.ofComponents
    (fun x => pathIso ((F.comp f.as g.as).evalAt x.as)) (by
      intro x y p
      have h := (FundamentalGroupoidFunctor.homotopicMapsNatIso (F.comp f.as g.as)).naturality p
      obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
      exact h))

private theorem cast_arrow {Y : Type w} [TopologicalSpace Y] {x y z : Y}
    (p : Path x y) (e : z = x) : arrow (p.cast e rfl) = eqToHom (congrArg at₀ e) ≫ arrow p := by
  subst z
  rw [eqToHom_refl,Category.id_comp]
  rfl

/-- A homotopy between composites gives equality of the corresponding
arrows, including the transport induced by reassociation in the base. -/
private theorem paste {Y : Type w} [TopologicalSpace Y] {x y t z : Y}
    (p : Path x y) (q : Path y t) (r : Path z t) {e : x = z}
    (H : (p.trans q).Homotopic (r.cast e rfl)) :
    arrow p ≫ arrow q = eqToHom (congrArg at₀ e) ≫ arrow r := by
  rw [← cast_arrow r e]
  exact (FundamentalGroupoid.fromPath_eq_iff_homotopic _ _).mpr H

private theorem triangle {Y : Type w} [TopologicalSpace Y] {x y t : Y}
    (p : Path x y) (q : Path y t) {e : x = t}
    (H : (p.trans q).Homotopic ((Path.refl t).cast e rfl)) :
    arrow p ≫ arrow q ≫ 𝟙 (at₀ t) = eqToHom (congrArg at₀ e) := by
  rw [Category.comp_id,paste _ _ _ H]
  exact Category.comp_id _

private theorem middle {Y : Type w} [TopologicalSpace Y] {x y t z z' : Y}
    (p : Path x y) (q : Path y t) (r : Path z z') (s : Path z' t) {e : x = z}
    (H : (p.trans q).Homotopic ((r.trans s).cast e rfl)) :
    arrow p ≫ arrow q ≫ 𝟙 (at₀ t) ≫ Groupoid.inv (arrow s) ≫ Groupoid.inv (arrow r) =
      eqToHom (congrArg at₀ e) := by
  have he : arrow p ≫ arrow q = eqToHom (congrArg at₀ e) ≫ arrow r ≫ arrow s :=
    paste p q _ H
  rw [Category.id_comp,← Category.assoc,he,Category.assoc,Category.assoc,
    ← Category.assoc (arrow s),Groupoid.comp_inv,Category.id_comp,Groupoid.comp_inv,
    Category.comp_id]

/-- The fundamental groupoids, with the specified comparisons. -/
def value : Pseudofunctor (LocallyDiscrete C) Cat.{w,w} :=
  pseudofunctorOfIsLocallyDiscrete F.cat F.functor F.identity F.compositor
    (by
      intro a b c d f g h
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext x
      rw [Cat.eqToHom_app]
      exact middle _ _ _ _ (F.triple f.as g.as h.as x.as))
    (by
      intro a b f
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext x
      rw [Cat.eqToHom_app]
      exact triangle _ _ (F.left f.as x.as))
    (by
      intro a b f
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext x
      rw [Cat.eqToHom_app]
      exact triangle _ _ (F.right f.as x.as))

end SpaceDiagram
end Wormholes.Source
