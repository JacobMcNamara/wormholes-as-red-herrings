module

public import Mathlib.CategoryTheory.Groupoid.Basic
public import Mathlib.CategoryTheory.EqToHom

/-!
# Hermitian structures and unitary isomorphisms (§3.2, (3.15))

Write P for the conjugate dual on the groupoid of isomorphisms,
acting covariantly by P(u) = (ū^∨)⁻¹. In the geometric application
an object X is a spatial 𝓧-manifold. A Hermitian structure is an
isomorphism ρ : X ⟶ P X subject to the conditions in `HermitianChoice`
and `FixesSlices`.

For an 𝓧-isomorphism u : X ⟶ Y there are two questions.
* Given ρ on X, which Hermitian structure on Y makes u unitary?
  `unique_transport` gives P(u) ρ u⁻¹.
* With σ already prescribed on Y, is u unitary? `lift_iff` tests
  σ u = P(u) ρ. In Lean `u ≫ σ` means σ ∘ u.

This implements the groupoid of Hermitian objects of Ferrer et al.,
Definition 2.1. The choice concerns structures. Every isomorphism
intertwining the chosen structures is included.
-/

@[expose] public noncomputable section

namespace Wormholes.Source
open CategoryTheory
universe u v

variable {C : Type u} [Groupoid.{v} C] {P : C ⥤ C}

/-- Select the admissible Hermitian structures ρ on each object. -/
abbrev HermitianPredicate (P : C ⥤ C) := ∀ X : C, (X ⟶ P.obj X) → Prop

/-- Transport a Hermitian structure along an isomorphism u. -/
def transportRho (P : C ⥤ C) {X Y : C} (u : X ⟶ Y) (r : X ⟶ P.obj X) :
    Y ⟶ P.obj Y :=
  Groupoid.inv u ≫ r ≫ P.map u

theorem intertwines_iff {X Y : C} (u : X ⟶ Y) (r : X ⟶ P.obj X) (s : Y ⟶ P.obj Y) :
    u ≫ s = r ≫ P.map u ↔ s = transportRho P u r := by
  rw [← cancel_epi u, transportRho, ← Category.assoc, Groupoid.comp_inv, Category.id_comp]

theorem transportRho_id {X : C} (r : X ⟶ P.obj X) :
    transportRho P (𝟙 X) r = r := by
  apply ((intertwines_iff _ _ _).mp _).symm
  rw [Category.id_comp, P.map_id, Category.comp_id]

theorem transportRho_comp {X Y Z : C} (u : X ⟶ Y) (v : Y ⟶ Z) (r : X ⟶ P.obj X) :
    transportRho P (u ≫ v) r = transportRho P v (transportRho P u r) := by
  apply ((intertwines_iff _ _ _).mp _).symm
  rw [Category.assoc, (intertwines_iff v _ _).mpr rfl, ← Category.assoc,
    (intertwines_iff u _ _).mpr rfl, Category.assoc, P.map_comp]

/-- Transport preserves admissibility. Several structures may be
admissible on the same object. -/
def StableUnderTransport (R : HermitianPredicate P) : Prop :=
  ∀ {X Y : C} (u : X ⟶ Y) {r : X ⟶ P.obj X}, R X r → R Y (transportRho P u r)

structure HermitianObject {C : Type u} [Groupoid.{v} C] {P : C ⥤ C} (R : HermitianPredicate P) where
  obj : C
  rho : obj ⟶ P.obj obj
  allowed : R obj rho

namespace HermitianObject

variable {R : HermitianPredicate P} {X Y Z : HermitianObject R}

/-- A unitary isomorphism is an underlying isomorphism satisfying
the Hermitian square for the given Hermitian structures at the domain and codomain. -/
structure UnitaryIso (X Y : HermitianObject R) where
  hom : X.obj ⟶ Y.obj
  square : hom ≫ Y.rho = X.rho ≫ P.map hom

@[ext] theorem UnitaryIso.ext {f g : UnitaryIso X Y} (h : f.hom = g.hom) : f = g := by
  cases f
  cases g
  congr

theorem UnitaryIso.inv_square (f : UnitaryIso X Y) :
    Groupoid.inv f.hom ≫ X.rho = Y.rho ≫ P.map (Groupoid.inv f.hom) := by
  rw [← cancel_epi f.hom, ← Category.assoc, Groupoid.comp_inv, Category.id_comp, ← Category.assoc,
    f.square, Category.assoc, ← P.map_comp, Groupoid.comp_inv, P.map_id, Category.comp_id]

instance groupoid (R : HermitianPredicate P) : Groupoid (HermitianObject R) where
  Hom := UnitaryIso
  id X := ⟨𝟙 _, by rw [P.map_id, Category.id_comp, Category.comp_id]⟩
  comp f g := ⟨f.hom ≫ g.hom, by
    rw [Category.assoc, g.square, ← Category.assoc, f.square, Category.assoc, P.map_comp]⟩
  inv f := ⟨Groupoid.inv f.hom, f.inv_square⟩
  id_comp f := UnitaryIso.ext (Category.id_comp f.hom)
  comp_id f := UnitaryIso.ext (Category.comp_id f.hom)
  assoc f g h := UnitaryIso.ext (Category.assoc f.hom g.hom h.hom)
  comp_inv f := UnitaryIso.ext (Groupoid.comp_inv _)
  inv_comp f := UnitaryIso.ext (Groupoid.inv_comp _)

def forget (R : HermitianPredicate P) : HermitianObject R ⥤ C where
  obj := obj
  map f := f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

instance (R : HermitianPredicate P) : (forget R).Faithful where
  map_injective := fun e => UnitaryIso.ext e

theorem lift_iff (u : X.obj ⟶ Y.obj) :
    (∃ f : X ⟶ Y, (forget R).map f = u) ↔ u ≫ Y.rho = X.rho ≫ P.map u := by
  constructor
  · rintro ⟨f,rfl⟩
    exact f.square
  · exact fun h => ⟨⟨u,h⟩,rfl⟩

def transport (h : StableUnderTransport R) (X : HermitianObject R) {Y : C} (u : X.obj ⟶ Y) :
    HermitianObject R :=
  ⟨Y,transportRho P u X.rho,h u X.allowed⟩

def change (h : StableUnderTransport R) (X : HermitianObject R) {Y : C} (u : X.obj ⟶ Y) :
    X ⟶ X.transport h u :=
  ⟨u,(intertwines_iff _ _ _).mpr rfl⟩

theorem ext (e : X.obj = Y.obj)
    (h : eqToHom e ≫ Y.rho = X.rho ≫ P.map (eqToHom e)) : X = Y := by
  rcases X with ⟨x,r,hx⟩
  rcases Y with ⟨y,s,hy⟩
  change x = y at e
  subst y
  change 𝟙 x ≫ s = r ≫ P.map (𝟙 x) at h
  rw [Category.id_comp, P.map_id, Category.comp_id] at h
  subst s
  rfl

/-- Given u and the Hermitian structure on its domain, there is
exactly one admissible target structure making u unitary. -/
theorem unique_transport (h : StableUnderTransport R) (X : HermitianObject R)
    {Y : C} (u : X.obj ⟶ Y) :
    ∃! s : Y ⟶ P.obj Y, R Y s ∧ u ≫ s = X.rho ≫ P.map u :=
  ⟨transportRho P u X.rho, ⟨h u X.allowed,(intertwines_iff _ _ _).mpr rfl⟩,
    fun s k => (intertwines_iff _ _ s).mp k.2⟩

end HermitianObject
end Wormholes.Source
