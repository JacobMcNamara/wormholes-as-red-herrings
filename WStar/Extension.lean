module

public import WStar.NormalRestriction
public import TauCeti.CategoryTheory.Dagger.Functor

/-!
# Normal extensions over a fixed restriction

The restriction is recorded as a specified unitary natural isomorphism.
This permits a universal property with a unique comparison even when
the ambient category contains isomorphic copies of its generators.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti

namespace WStar

variable {A C D : Type*} [Category* A] [Category* C] [Category* D]
  [Preadditive C] [Linear ℂ C] [DaggerCategory C] [∀ X Y : C, Norm (X ⟶ Y)]
  [Preadditive D] [Linear ℂ D] [DaggerCategory D] [∀ X Y : D, Norm (X ⟶ Y)]

/-- A linear normal dagger functor extending the given functor on the
generators, together with its specified unitary comparison. -/
structure Extension (preduals₁ : Presentation C) (preduals₂ : Presentation D) (I : A ⥤ C) (F : A ⥤ D) where
  functor : C ⥤ D
  [additive : functor.Additive]
  [linear : functor.Linear ℂ]
  [dagger : functor.PreservesDagger]
  normal : preduals₁.Normal preduals₂ functor
  restriction : F ≅ I ⋙ functor
  unitary : ∀ X, IsUnitary (restriction.hom.app X)

attribute [instance] Extension.additive Extension.linear Extension.dagger

namespace Extension

variable {preduals₁ : Presentation C} {preduals₂ : Presentation D} {I : A ⥤ C} {F : A ⥤ D}
  (E : Extension preduals₁ preduals₂ I F)

/-- Naturality on the full image, in terms of the ambient hom spaces. -/
theorem natural_preimage [I.Full] {X Y : A} (f : I.obj X ⟶ I.obj Y) :
    F.map (I.preimage f) ≫ E.restriction.hom.app Y =
      E.restriction.hom.app X ≫ E.functor.map f := by
  simpa only [Functor.comp_map, Functor.map_preimage] using
    E.restriction.hom.naturality (I.preimage f)

include E in
/-- Weak-star continuity on the full image is necessary for extension. -/
theorem normalOn [I.Full] : preduals₁.NormalOn preduals₂ I F := by
  intro X Y
  have e : (fun f => F.map (I.preimage (X := X) (Y := Y) f)) =
      fun f => E.restriction.hom.app X ≫ E.functor.map f ≫ E.restriction.inv.app Y := by
    funext f
    rw [← Category.assoc, ← E.natural_preimage, Category.assoc]
    simp
  rw [e]
  exact (preduals₂.precomp _).comp ((preduals₂.postcomp _).comp (E.normal _ _))

end Extension
end WStar
