module

public import Wormholes.GermStructureSheaves
public import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# Compact regions with a germ of an 𝓧-structure

As in §3.1, a morphism from (A,x) to (B,y) identifies x with the
pullback of y. For a sheaf of sets the identification is the equality
`action.pull f y = x`. It is unique when it exists.

The construction works for any class `admissibility` of maps satisfying `Rule`.
In the smooth case of interest these are local diffeomorphisms.
An 𝓧-isomorphism requires the underlying map of germs to be invertible
(`isoEquiv`).
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ

open CategoryTheory

universe v u w

variable {I : Type v} {X : I → Type u} [∀ i, TopologicalSpace (X i)]
  {admissibility : Rule X} {sheaves : StructureSheaves.{v,u,w} X}

/-- A compact region with a germ of an 𝓧-structure along it. -/
structure StructuredRegion (action : Action admissibility sheaves) where
  region : Region admissibility
  xStructure : sheaves.At region

namespace StructuredRegion

variable {action : Action admissibility sheaves}

instance category (action : Action admissibility sheaves) : Category (StructuredRegion action) where
  Hom A B := {f : A.region ⟶ B.region // action.pull f B.xStructure = A.xStructure}
  id A := ⟨𝟙 A.region, action.identity A.region A.xStructure⟩
  comp {A B C} f g := ⟨f.val ≫ g.val, by rw [action.comp, g.property, f.property]⟩
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f g h := Subtype.ext (Category.assoc f.val g.val h.val)

variable {A B C : StructuredRegion action}

@[ext] theorem hom_ext {f g : A ⟶ B} (h : f.val = g.val) : f = g := Subtype.ext h

@[simp] theorem id_val (A : StructuredRegion action) : (𝟙 A : A ⟶ A).val = 𝟙 A.region := rfl

@[simp] theorem comp_val (f : A ⟶ B) (g : B ⟶ C) : (f ≫ g).val = f.val ≫ g.val := rfl

def forget (action : Action admissibility sheaves) : StructuredRegion action ⥤ Region admissibility where
  obj A := A.region
  map f := f.val
  map_id _ := rfl
  map_comp _ _ := rfl

instance forget_faithful (action : Action admissibility sheaves) : (forget action).Faithful where
  map_injective := fun h => hom_ext h

theorem pull_inv (i : A.region ≅ B.region) (h : action.pull i.hom B.xStructure = A.xStructure) :
    action.pull i.inv A.xStructure = B.xStructure := by
  rw [← h, ← action.comp, i.inv_hom_id, action.identity]

def iso (i : A.region ≅ B.region) (h : action.pull i.hom B.xStructure = A.xStructure) : A ≅ B where
  hom := ⟨i.hom, h⟩
  inv := ⟨i.inv, pull_inv i h⟩
  hom_inv_id := hom_ext i.hom_inv_id
  inv_hom_id := hom_ext i.inv_hom_id

@[simp] theorem forget_iso (i : A.region ≅ B.region) (h : action.pull i.hom B.xStructure = A.xStructure) :
    (forget action).mapIso (iso i h) = i := Iso.ext rfl

/-- Isomorphisms are precisely the isomorphisms of regions that preserve the 𝓧-structures. -/
def isoEquiv (A B : StructuredRegion action) :
    {i : A.region ≅ B.region // action.pull i.hom B.xStructure = A.xStructure} ≃ (A ≅ B) where
  toFun i := iso i.val i.property
  invFun j := ⟨(forget action).mapIso j, j.hom.property⟩
  left_inv i := Subtype.ext (forget_iso i.val i.property)
  right_inv _ := Iso.ext (hom_ext rfl)

end StructuredRegion

end Wormholes.Spatial.Germ
