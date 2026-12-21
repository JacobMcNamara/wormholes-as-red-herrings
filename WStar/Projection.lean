module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Linear.Karoubi
public import TauCeti.CategoryTheory.Dagger.Functor
public import Mathlib.Basic.Complex.Basic

/-!
# Projection completion of a dagger category

Restrict the Karoubi envelope to self-adjoint idempotents. The adjoint
then reverses supported arrows, and the usual splitting has adjoint legs.
The categorical construction needs no norm or predual. For a complex-linear
category the same homs can be realized as submodules of the ambient homs.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Idempotents TauCeti

namespace WStar

variable (C : Type*) [Category* C] [DaggerCategory C]

/-- Keep exactly the orthogonal projections in the Karoubi envelope. -/
def selfAdjoint : ObjectProperty (Karoubi C) := fun P => dagger P.p = P.p

/-- The dagger Karoubi envelope. -/
abbrev Projection := (selfAdjoint C).FullSubcategory

namespace Projection

variable {C} {X Y Z : Projection C}

theorem self (X : Projection C) : dagger X.obj.p = X.obj.p := X.property

/-- On underlying arrows the dagger is the given one. -/
instance : DaggerCategory (Projection C) where
  dagger {X Y} f := ObjectProperty.homMk ⟨dagger f.hom.f, by
    have h := congrArg dagger f.hom.comm
    simpa only [dagger_comp, Category.assoc, self] using h⟩
  dagger_id X := ObjectProperty.hom_ext _ (Karoubi.Hom.ext (self X))
  dagger_comp f g := ObjectProperty.hom_ext _ (Karoubi.Hom.ext (dagger_comp f.hom.f g.hom.f))
  dagger_dagger f := ObjectProperty.hom_ext _ (Karoubi.Hom.ext (dagger_dagger f.hom.f))

@[simp] theorem dagger_f (f : X ⟶ Y) : (dagger f).hom.f = dagger f.hom.f := rfl

/-- A projection on a projection is represented on the original ambient object. -/
def range (e : X ⟶ X) (he : e ≫ e = e) (hs : dagger e = e) : Projection C :=
  ⟨⟨X.obj.X, e.hom.f, congrArg (fun k : X ⟶ X => k.hom.f) he⟩,
    congrArg (fun k : X ⟶ X => k.hom.f) hs⟩

/-- The inclusion of the subprojection represented by `e`. -/
def inclusion (e : X ⟶ X) (he : e ≫ e = e) (hs : dagger e = e) :
    range e he hs ⟶ X :=
  ObjectProperty.homMk ⟨e.hom.f, by
    change e.hom.f ≫ e.hom.f ≫ X.obj.p = e.hom.f
    rw [Karoubi.comp_p]
    exact (range e he hs).obj.idem⟩

/-- Every self-adjoint idempotent splits by an isometry, even before enrichment. -/
theorem splits (e : X ⟶ X) (he : e ≫ e = e) (hs : dagger e = e) :
    ∃ (Y : Projection C) (i : Y ⟶ X), i ≫ dagger i = 𝟙 Y ∧ dagger i ≫ i = e := by
  have h : dagger e.hom.f = e.hom.f := (range e he hs).property
  refine ⟨range e he hs, inclusion e he hs, ?_, ?_⟩
  · apply ObjectProperty.hom_ext
    apply Karoubi.Hom.ext
    change e.hom.f ≫ dagger e.hom.f = e.hom.f
    rw [h]
    exact (range e he hs).obj.idem
  · apply ObjectProperty.hom_ext
    apply Karoubi.Hom.ext
    change dagger e.hom.f ≫ e.hom.f = e.hom.f
    rw [h]
    exact (range e he hs).obj.idem

end Projection

section Linear

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]

/-- The corner inside the original hom space. The two separate equations
are useful for operator norms and matrix coefficients. -/
def corner (P Q : Karoubi C) : Submodule ℂ (P.X ⟶ Q.X) where
  carrier := {f | P.p ≫ f = f ∧ f ≫ Q.p = f}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg
    simp only [Set.mem_ofPred_eq, Preadditive.comp_add, Preadditive.add_comp,
      hf.1, hf.2, hg.1, hg.2, and_self]
  smul_mem' := by
    intro c f hf
    simp only [Set.mem_ofPred_eq, Linear.comp_smul, Linear.smul_comp, hf.1, hf.2, and_self]

/-- The two support equations give exactly the ordinary Karoubi homs,
including their linear structure. -/
def cornerEquiv (P Q : Karoubi C) : corner P Q ≃ₗ[ℂ] (P ⟶ Q) where
  toFun f := ⟨f.val, by rw [f.property.2, f.property.1]⟩
  invFun f := ⟨f.f, Karoubi.p_comp f, Karoubi.comp_p f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Linear
end WStar
