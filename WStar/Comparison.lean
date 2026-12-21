module

public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.InducedCategory
public import TauCeti.CategoryTheory.Dagger.Basic

/-!
# Equivalence via specified comparison isomorphisms

Keep the given isomorphisms as counit components. In particular a choice
of unitary comparisons yields unitary components in both directions.
-/

@[expose] public section

open CategoryTheory

namespace WStar.Comparison

variable {A C : Type*} [Category* C] (F : A → C) (preimage : C → A) (e : ∀ X, F (preimage X) ≅ X)

/-- The quasi-inverse sends X to preimage X and acts on morphisms via e X : F (preimage X) ≅ X. -/
def inducedInverse : C ⥤ InducedCategory C F where
  obj X := preimage X
  map {X Y} f := InducedCategory.homMk ((e X).hom ≫ f ≫ (e Y).inv)
  map_id X := by
    apply InducedCategory.hom_ext
    change (e X).hom ≫ 𝟙 X ≫ (e X).inv = 𝟙 _
    simp
  map_comp {X Y Z} f g := by
    apply InducedCategory.hom_ext
    change (e X).hom ≫ (f ≫ g) ≫ (e Z).inv =
      ((e X).hom ≫ f ≫ (e Y).inv) ≫ (e Y).hom ≫ g ≫ (e Z).inv
    simp

def inducedUnit : 𝟭 (InducedCategory C F) ≅ inducedFunctor F ⋙ inducedInverse F preimage e :=
  NatIso.ofComponents (fun a => InducedCategory.isoMk (e (F a)).symm) (by
    intro a b f
    apply InducedCategory.hom_ext
    change f.hom ≫ (e (F b)).inv = (e (F a)).inv ≫ (e (F a)).hom ≫ f.hom ≫ (e (F b)).inv
    simp)

def inducedCounit : inducedInverse F preimage e ⋙ inducedFunctor F ≅ 𝟭 C :=
  NatIso.ofComponents e (by
    intro X Y f
    change ((e X).hom ≫ f ≫ (e Y).inv) ≫ (e Y).hom = (e X).hom ≫ f
    simp)

/-- Equivalence with the prescribed counit, without choosing representatives. -/
def inducedEquiv : InducedCategory C F ≌ C where
  functor := inducedFunctor F
  inverse := inducedInverse F preimage e
  unitIso := inducedUnit F preimage e
  counitIso := inducedCounit F preimage e
  functor_unitIso_comp X := (e (F X)).inv_hom_id

section Dagger

open TauCeti

variable [DaggerCategory C] (hu : ∀ X, (e X).inv = dagger (e X).hom)

include hu

/-- A unitary comparison gives a unitary counit. -/
theorem counit_inv (X : C) :
    (inducedEquiv F preimage e).counitIso.inv.app X =
      dagger ((inducedEquiv F preimage e).counitIso.hom.app X) :=
  hu X

/-- The unit is also unitary, tested in the inducing category. -/
theorem unit_inv (X : InducedCategory C F) :
    ((inducedEquiv F preimage e).unitIso.inv.app X).hom =
      dagger ((inducedEquiv F preimage e).unitIso.hom.app X).hom :=
  (dagger_dagger (e (F X)).hom).symm.trans (congrArg dagger (hu (F X)).symm)

omit hu in
/-- Transport by unitaries respects the dagger, independently of linearity. -/
theorem dagger_transport {X Y X' Y' : C} (a : X' ≅ X) (b : Y' ≅ Y)
    (ha : a.inv = dagger a.hom) (hb : b.inv = dagger b.hom) (f : X ⟶ Y) :
    dagger (a.hom ≫ f ≫ b.inv) = b.hom ≫ dagger f ≫ a.inv := by
  rw [dagger_comp, dagger_comp, hb, dagger_dagger, ha, Category.assoc]

end Dagger
end WStar.Comparison
