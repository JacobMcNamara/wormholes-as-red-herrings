module

public import Mathlib.CategoryTheory.NatIso

/-!
# Transport of a resolution by an isomorphism at every object

A candidate action on the sums is forced by evaluation. Every inclusion
of a summand intertwines that action if its composite with evaluation
is natural. This lemma is independent of the analytic construction.
-/

@[expose] public section

open CategoryTheory

namespace Wormholes.Resolution

variable {C : Type*} [Category* C] (objectMap : C → C) (e : ∀ X, objectMap X ≅ X)

def functor : C ⥤ C where
  obj := objectMap
  map {X Y} f := (e X).hom ≫ f ≫ (e Y).inv
  map_id X := by simp
  map_comp {X Y Z} f g := by simp

def iso : functor objectMap e ≅ 𝟭 C :=
  NatIso.ofComponents e (by
    intro X Y f
    change ((e X).hom ≫ f ≫ (e Y).inv) ≫ (e Y).hom = (e X).hom ≫ f
    simp)

theorem inclusion_natural (F : C ⥤ C) (j : ∀ X, F.obj X ⟶ objectMap X) (a : ∀ X, F.obj X ⟶ X)
    (he : ∀ X, j X ≫ (e X).hom = a X)
    (hn : ∀ {X Y} (f : X ⟶ Y), F.map f ≫ a Y = a X ≫ f)
    {X Y} (f : X ⟶ Y) :
    F.map f ≫ j Y = j X ≫ (functor objectMap e).map f := by
  apply (cancel_mono (e Y).hom).mp
  rw [Category.assoc, he, hn]
  change a X ≫ f = (j X ≫ (e X).hom ≫ f ≫ (e Y).inv) ≫ (e Y).hom
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc, he]

end Wormholes.Resolution
