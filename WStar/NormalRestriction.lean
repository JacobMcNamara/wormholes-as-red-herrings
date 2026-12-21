module

public import WStar.NormalFunctor

/-!
# Normal functors defined on a full subcategory

The original category and its completion may live in different
hom universes. Testing normality with the preduals of the ambient
category does not require resizing either category.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace WStar.Presentation

variable {A C D : Type*} [Category* A] [Category* C] [Category* D]
  [Preadditive C] [Linear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)]
  [Preadditive D] [Linear ℂ D] [∀ X Y : D, Norm (X ⟶ Y)]
  (preduals₁ : Presentation C) (preduals₂ : Presentation D) (i : A ⥤ C) [i.Full] (F : A ⥤ D)

/-- Normality on the full image, measured by ambient preduals. -/
def NormalOn : Prop :=
  ∀ X Y, (preduals₁.hom (i.obj X) (i.obj Y)).Normal (preduals₂.hom (F.obj X) (F.obj Y))
    (fun g => F.map (i.preimage (X := X) (Y := Y) g))

variable {preduals₁ preduals₂ i F}

theorem Normal.restrict {normalFunctor : C ⥤ D} (h : preduals₁.Normal preduals₂ normalFunctor) (i : A ⥤ C) [i.Full] :
    preduals₁.NormalOn preduals₂ i (i ⋙ normalFunctor) := by
  intro X Y
  simp only [Functor.comp_obj, Functor.comp_map, Functor.map_preimage]
  exact h _ _

variable [Preadditive A] [Linear ℂ A] [∀ X Y : A, Norm (X ⟶ Y)]
  {preduals₃ : Presentation A} [i.Faithful]

theorem NormalOn.normal (h : preduals₁.NormalOn preduals₂ i F) (hi : preduals₃.Normal preduals₁ i) :
    preduals₃.Normal preduals₂ F := by
  intro X Y
  have e := (h X Y).comp (hi X Y)
  simpa only [Function.comp_def, Functor.preimage_map] using e

omit [i.Faithful] in
theorem normalOn_of_preimage (h : preduals₃.Normal preduals₂ F)
    (hi : ∀ X Y, (preduals₁.hom (i.obj X) (i.obj Y)).Normal (preduals₃.hom X Y) i.preimage) :
    preduals₁.NormalOn preduals₂ i F :=
  fun X Y => (h X Y).comp (hi X Y)

end WStar.Presentation
