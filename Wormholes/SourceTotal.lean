module

public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import Mathlib.CategoryTheory.Groupoid

/-!
# 𝓧-isomorphisms of 𝓧-manifolds

A map over a base arrow factors as a map in the fiber at the domain followed by
the Cartesian lift of the base arrow. Thus a base isomorphism and a fiber
isomorphism give an isomorphism in the total category. For groupoid-valued
sources the projection reflects isomorphisms.
-/

@[expose] public noncomputable section

namespace Wormholes.Source

open CategoryTheory Opposite
open CategoryTheory.Pseudofunctor.CoGrothendieck

universe u v u' v'

variable {C : Type u} [Category.{v} C] {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v',u'}}
  {X Y : F.CoGrothendieck}

/-- The total morphism with the prescribed underlying map and fiber comparison. -/
def homOver (f : X.base ⟶ Y.base)
    (a : X.fiber ⟶ (F.map f.op.toLoc).toFunctor.obj Y.fiber) : X ⟶ Y :=
  ⟨f,a⟩

@[simp] theorem homOver_base (f : X.base ⟶ Y.base)
    (a : X.fiber ⟶ (F.map f.op.toLoc).toFunctor.obj Y.fiber) :
    (homOver (X := X) (Y := Y) f a).base = f := rfl

@[simp] theorem homOver_fiber (f : X.base ⟶ Y.base)
    (a : X.fiber ⟶ (F.map f.op.toLoc).toFunctor.obj Y.fiber) :
    (homOver (X := X) (Y := Y) f a).fiber = a := rfl

theorem homOver_injective (f : X.base ⟶ Y.base) :
    Function.Injective (homOver (X := X) (Y := Y) f) := by
  intro a b e
  cases e
  rfl

/-- All total morphisms above a fixed arrow are parametrized by the fiber comparison. -/
def homOverEquiv (f : X.base ⟶ Y.base) :
    (X.fiber ⟶ (F.map f.op.toLoc).toFunctor.obj Y.fiber) ≃ {g : X ⟶ Y // g.base = f} :=
  Equiv.ofBijective (fun a => ⟨homOver f a, rfl⟩) (by
    constructor
    · exact fun _ _ h => homOver_injective (X := X) (Y := Y) f (congrArg Subtype.val h)
    · rintro ⟨g,rfl⟩
      exact ⟨g.fiber, rfl⟩)

@[simp] theorem homOverEquiv_apply (f : X.base ⟶ Y.base)
    (a : X.fiber ⟶ (F.map f.op.toLoc).toFunctor.obj Y.fiber) :
    (homOverEquiv (X := X) (Y := Y) f a).val = homOver f a := rfl

theorem homOver_factor (f : X.base ⟶ Y.base)
    (a : X.fiber ⟶ (F.map f.op.toLoc).toFunctor.obj Y.fiber) :
    homOver (X := X) (Y := Y) f a =
      (ι F X.base).map a ≫ cartesianLift (F := F) Y.fiber f := by
  symm
  let Z : F.CoGrothendieck := domainCartesianLift (F := F) Y.fiber f
  let l : Z ⟶ Y := cartesianLift (F := F) Y.fiber f
  obtain ⟨hb,he⟩ := (Hom.ext_iff _ _).mp (Category.id_comp l)
  refine Hom.ext _ _ hb ?_
  have h := congrArg (fun t => a ≫ t) he
  change (a ≫ (Hom.fiber (𝟙 Z))) ≫ (F.map (Hom.base (𝟙 Z)).op.toLoc).toFunctor.map l.fiber ≫
    (F.mapComp l.base.op.toLoc (Hom.base (𝟙 Z)).op.toLoc).inv.toNatTrans.app Y.fiber =
    a ≫ eqToHom _
  rw [Category.assoc]
  change a ≫ (Hom.fiber (𝟙 Z ≫ l)) = a ≫ _
  exact h.trans (congrArg (fun t => a ≫ t) (Category.id_comp _))

/-- No groupoid hypothesis is needed when the fiber comparison itself is invertible. -/
theorem homOver_isIso (f : X.base ⟶ Y.base)
    (a : X.fiber ⟶ (F.map f.op.toLoc).toFunctor.obj Y.fiber) [IsIso f] [IsIso a] :
    IsIso (homOver (X := X) (Y := Y) f a) := by
  have := isStronglyCartesian_homCartesianLift (F := F) Y.fiber f
  have hr := Functor.IsStronglyCartesian.isIso_of_base_isIso (forget F) f
    (cartesianLift (F := F) Y.fiber f)
  rw [homOver_factor]
  exact IsIso.comp_isIso' ((ι F X.base).map_isIso a) hr

/-- Construct an isomorphism over the given base isomorphism by identifying
the fiber at the domain object with the pullback of the target fiber object. -/
def isoOver (e : X.base ≅ Y.base)
    (a : X.fiber ≅ (F.map e.hom.op.toLoc).toFunctor.obj Y.fiber) : X ≅ Y := by
  haveI := homOver_isIso (X := X) (Y := Y) e.hom a.hom
  exact asIso (homOver e.hom a.hom)

@[simp] theorem isoOver_hom (e : X.base ≅ Y.base)
    (a : X.fiber ≅ (F.map e.hom.op.toLoc).toFunctor.obj Y.fiber) :
    (isoOver (X := X) (Y := Y) e a).hom = homOver e.hom a.hom := rfl

@[simp] theorem isoOver_base (e : X.base ≅ Y.base)
    (a : X.fiber ≅ (F.map e.hom.op.toLoc).toFunctor.obj Y.fiber) :
    (forget F).mapIso (isoOver (X := X) (Y := Y) e a) = e :=
  Iso.ext rfl

@[simp] theorem isoOver_inv_base (e : X.base ≅ Y.base)
    (a : X.fiber ≅ (F.map e.hom.op.toLoc).toFunctor.obj Y.fiber) :
    (isoOver (X := X) (Y := Y) e a).inv.base = e.inv :=
  congrArg Iso.inv (isoOver_base (X := X) (Y := Y) e a)

theorem isoOver_injective (e : X.base ≅ Y.base) :
    Function.Injective (isoOver (X := X) (Y := Y) e) := by
  intro a b h
  apply Iso.ext
  exact homOver_injective (X := X) (Y := Y) e.hom (congrArg Iso.hom h)

variable [hG : ∀ S : C, IsGroupoid (F.obj (.mk (op S)))]

/-- The projection of a category of groupoid-valued sources reflects isomorphisms. -/
instance forget_reflectsIsomorphisms : (forget F).ReflectsIsomorphisms where
  reflects f hf := by
    have : IsIso f.base := hf
    exact homOver_isIso (X := _) (Y := _) f.base f.fiber

theorem isIso_iff_base (f : X ⟶ Y) : IsIso f ↔ IsIso f.base :=
  (isIso_iff_of_reflects_iso f (forget F)).symm

/-- In groupoid-valued sources, every isomorphism above a fixed base isomorphism
comes from exactly one isomorphism with the pulled back fiber object. -/
def isoOverEquiv (e : X.base ≅ Y.base) :
    (X.fiber ≅ (F.map e.hom.op.toLoc).toFunctor.obj Y.fiber) ≃
      {i : X ≅ Y // (forget F).mapIso i = e} :=
  Equiv.ofBijective (fun a => ⟨isoOver e a, isoOver_base e a⟩) (by
    constructor
    · exact fun _ _ h => isoOver_injective (X := X) (Y := Y) e (congrArg Subtype.val h)
    · rintro ⟨i,rfl⟩
      have : IsIso i.hom.fiber := (hG X.base).all_isIso _
      let a := asIso i.hom.fiber
      exact ⟨a, Subtype.ext (Iso.ext rfl)⟩)

@[simp] theorem isoOverEquiv_apply (e : X.base ≅ Y.base)
    (a : X.fiber ≅ (F.map e.hom.op.toLoc).toFunctor.obj Y.fiber) :
    (isoOverEquiv (X := X) (Y := Y) e a).val = isoOver e a := rfl

end Wormholes.Source
