module

public import WStar.FullEmbedding
public import WStar.NormalRestriction
public import WStar.TensorGenerators
public import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Full subcategories of a W*-category

Use the inherited dagger and norm on the actual Mathlib full subcategory.
The ambient preduals make both inclusion and its inverse on each hom
space normal. All instances here are scoped.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti

namespace WStar.FullSubcategory

variable {C : Type*} [Category* C] (A : ObjectProperty C)

scoped instance daggerCategory [DaggerCategory C] : DaggerCategory A.FullSubcategory where
  dagger f := ObjectProperty.homMk (dagger f.hom)
  dagger_id X := ObjectProperty.hom_ext _ (dagger_id X.obj)
  dagger_comp f g := ObjectProperty.hom_ext _ (dagger_comp f.hom g.hom)
  dagger_dagger f := ObjectProperty.hom_ext _ (dagger_dagger f.hom)

scoped instance preservesDagger [DaggerCategory C] : A.ι.PreservesDagger where
  map_dagger _ := rfl

variable [Preadditive C] [Linear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)]

scoped instance norm (X Y : A.FullSubcategory) : Norm (X ⟶ Y) := ⟨fun f => ‖f.hom‖⟩

omit [Preadditive C] [Linear ℂ C] in
theorem norm_map {X Y : A.FullSubcategory} (f : X ⟶ Y) : ‖A.ι.map f‖ = ‖f‖ := rfl

def presentation (preduals₁ : Presentation C) : Presentation A.FullSubcategory :=
  preduals₁.induced A.ι (norm_map A)

theorem normal (preduals₁ : Presentation C) : (presentation A preduals₁).Normal preduals₁ A.ι :=
  preduals₁.normal_induced _ (norm_map A)

theorem normalOn {D : Type*} [Category* D] [Preadditive D] [Linear ℂ D]
    [∀ X Y : D, Norm (X ⟶ Y)] {preduals₁ : Presentation C} {preduals₂ : Presentation D}
    {F : A.FullSubcategory ⥤ D} (h : (presentation A preduals₁).Normal preduals₂ F) :
    preduals₁.NormalOn preduals₂ A.ι F :=
  Presentation.normalOn_of_preimage h (preduals₁.normal_preimage _ (norm_map A))

variable [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]

scoped instance daggerPreadditive : DaggerPreadditive A.FullSubcategory where
  dagger_add f g := ObjectProperty.hom_ext _ (dagger_add f.hom g.hom)

scoped instance daggerLinear : DaggerLinear ℂ A.FullSubcategory where
  dagger_smul c f := ObjectProperty.hom_ext _ (dagger_smul c f.hom)

scoped instance cStarCategory [CStarCategory C] : CStarCategory A.FullSubcategory :=
  cStarCategory_of_embedding A.ι (norm_map A)

open MonoidalCategory

omit [DaggerPreadditive C] [DaggerLinear ℂ C] in
theorem tensorAction [MonoidalCategory C] [A.IsMonoidal] {preduals₁ : Presentation C}
    (tensorStructure : preduals₁.TensorAction) : (presentation A preduals₁).TensorAction where
  left X Y Z := by
    have h := (preduals₁.normal_preimage A.ι (norm_map A) (X ⊗ Y) (X ⊗ Z)).comp
      ((tensorStructure.left X.obj Y.obj Z.obj).comp (normal A preduals₁ Y Z))
    change (preduals₁.induced A.ι (norm_map A) |>.hom _ _).Normal _
      (fun f => A.ι.preimage (A.ι.map (X ◁ f))) at h
    simp only [Functor.preimage_map] at h
    exact h
  right X Y Z := by
    have h := (preduals₁.normal_preimage A.ι (norm_map A) (Y ⊗ X) (Z ⊗ X)).comp
      ((tensorStructure.right X.obj Y.obj Z.obj).comp (normal A preduals₁ Y Z))
    change (preduals₁.induced A.ι (norm_map A) |>.hom _ _).Normal _
      (fun f => A.ι.preimage (A.ι.map (f ▷ X))) at h
    simp only [Functor.preimage_map] at h
    exact h
  adjoint f g := ObjectProperty.hom_ext _ (tensorStructure.adjoint f.hom g.hom)

end WStar.FullSubcategory
