module

public import WStar.HilbertPresheaf
public import WStar.HilbertPresentation
public import WStar.NormalFunctor
public import WStar.UnitaryPreimage
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# The category of normal linear dagger Hilbert presheaves

On the full subcategory with the specified functors, arbitrary natural
transformations carry the pointwise dagger. A separately normal
Hilbert pairing gives an ordinary linear dagger Yoneda embedding when
it is fully faithful.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti
open scoped WStar.OppositeCategory

namespace WStar.Hilbert

universe v

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  [∀ X Y : C, Norm (X ⟶ Y)] (preduals : Presentation C)

def presheaves : ObjectProperty (Cᵒᵖ ⥤ HilbertCat.{0,v} ℂ) :=
  fun F => F.Additive ∧ F.Linear ℂ ∧ F.PreservesDagger ∧ preduals.opposite.Normal presentation F

abbrev Presheaf := (presheaves.{v} preduals).FullSubcategory

namespace Presheaf

variable {preduals}

instance (F : Presheaf.{v} preduals) : F.obj.Additive := F.property.1
instance (F : Presheaf.{v} preduals) : F.obj.Linear ℂ := F.property.2.1
instance (F : Presheaf.{v} preduals) : F.obj.PreservesDagger := F.property.2.2.1

theorem normal (F : Presheaf.{v} preduals) : preduals.opposite.Normal presentation F.obj :=
  F.property.2.2.2

instance : DaggerCategory (Presheaf.{v} preduals) where
  dagger f := ObjectProperty.homMk f.hom.dagger
  dagger_id F := ObjectProperty.hom_ext _ (NatTrans.dagger_id F.obj)
  dagger_comp f g := ObjectProperty.hom_ext _ (NatTrans.dagger_comp f.hom g.hom)
  dagger_dagger f := ObjectProperty.hom_ext _ (NatTrans.dagger_dagger f.hom)

theorem dagger_hom {F targetPresheaf : Presheaf.{v} preduals} (f : F ⟶ targetPresheaf) :
    (dagger f).hom = f.hom.dagger := rfl

/-- Evaluation at one test object. -/
def evaluate (preduals : Presentation C) (X : C) : Presheaf.{v} preduals ⥤ HilbertCat.{0,v} ℂ where
  obj F := F.obj.obj (Opposite.op X)
  map f := f.hom.app (Opposite.op X)

instance (X : C) : (evaluate.{v} preduals X).PreservesDagger where
  map_dagger f := NatTrans.dagger_app f.hom (Opposite.op X)

instance (X : C) : (evaluate.{v} preduals X).Additive where
  map_add := by intros; rfl

instance (X : C) : (evaluate.{v} preduals X).Linear ℂ where
  map_smul := by intros; rfl

end Presheaf

namespace Pairing

variable (P : Pairing.{v} C)
  (n : ∀ Y, preduals.opposite.Normal presentation (P.against Y))

/-- The Yoneda functor with its codomain restricted to W*-functors. -/
def normalYoneda : C ⥤ Presheaf.{v} preduals :=
  (presheaves preduals).lift P.yoneda
    (fun Y => ⟨inferInstanceAs (P.against Y).Additive,
      inferInstanceAs ((P.against Y).Linear ℂ),
      inferInstanceAs (P.against Y).PreservesDagger, n Y⟩)

instance : (P.normalYoneda preduals n).PreservesDagger where
  map_dagger f := ObjectProperty.hom_ext _ (P.transform_dagger f)

instance : (P.normalYoneda preduals n).Additive where
  map_add {_ _} {f g} := ObjectProperty.hom_ext _ (NatTrans.ext
    (funext fun X => P.post_add X.unop f g))

instance : (P.normalYoneda preduals n).Linear ℂ where
  map_smul f c := ObjectProperty.hom_ext _ (NatTrans.ext
    (funext fun X => P.post_smul X.unop c f))

/-- Full faithfulness is unchanged upon restricting the target. -/
def normalFullyFaithful (h : P.yoneda.FullyFaithful) : (P.normalYoneda preduals n).FullyFaithful where
  preimage f := h.preimage f.hom
  map_preimage f := ObjectProperty.hom_ext _ (h.map_preimage f.hom)
  preimage_map f := h.preimage_map f

end Pairing
end WStar.Hilbert
