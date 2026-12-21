module

public import WStar.FullTensorator
public import WStar.CauchyExtension
public import WStar.ExtensionComparison
public import WStar.MonoidalComparison

/-!
# Extending normal functors on a full generating subcategory

A normal linear dagger functor extends uniquely over its restriction.
For a braided functor with unitary structure maps, first transport this
structure to the actual restriction of the extension and then extend
its tensorator. The restriction comparison is monoidal by construction.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal TauCeti

namespace WStar.FullSubcategory

universe w

section

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

theorem restriction_ε (A : ObjectProperty C) [A.IsMonoidal] (H : C ⥤ D) [H.LaxMonoidal] :
    ε (A.ι ⋙ H) = ε H := by
  rw [comp_ε, ObjectProperty.ι_ε, H.map_id, Category.comp_id]

theorem restriction_μ (A : ObjectProperty C) [A.IsMonoidal] (H : C ⥤ D) [H.LaxMonoidal]
    (X Y : A.FullSubcategory) : μ (A.ι ⋙ H) X Y = μ H X.obj Y.obj := by
  rw [comp_μ, ObjectProperty.ι_μ, H.map_id, Category.comp_id]
  rfl

variable {A : ObjectProperty C} [A.IsMonoidal] {F : A.FullSubcategory ⥤ D}
  [F.LaxMonoidal] {H : C ⥤ D} [H.LaxMonoidal]

private theorem restriction_monoidal (i : F ≅ A.ι ⋙ H)
    (u : ε H = ε F ≫ i.hom.app (𝟙_ A.FullSubcategory))
    (m : ∀ X Y, μ H X.obj Y.obj = (i.inv.app X ⊗ₘ i.inv.app Y) ≫ μ F X Y ≫ i.hom.app (X ⊗ Y)) :
    i.hom.IsMonoidal where
  unit := by rw [restriction_ε, u]
  tensor X Y := by
    rw [restriction_μ, m, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id_app,
      Iso.hom_inv_id_app, id_tensorHom_id, Category.id_comp]

end

variable {C D : Type*} [Category* C] [Category* D]
  [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  [DaggerPreadditive C] [DaggerLinear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  [Preadditive D] [Linear ℂ D] [DaggerCategory D]
  [DaggerPreadditive D] [DaggerLinear ℂ D] [∀ X Y : D, Norm (X ⟶ Y)] [CStarCategory D]
  {A : ObjectProperty C} {preduals₁ : Presentation C} {preduals₂ : Presentation D}
  {F : A.FullSubcategory ⥤ D} [F.Additive] [F.Linear ℂ] [F.PreservesDagger]

theorem universal (g : Generates.{w} A.ι) (h : (presentation A preduals₁).Normal preduals₂ F)
    (c : IsCauchyComplete.{w} D) :
    ∃ E : Extension preduals₁ preduals₂ A.ι F, ∀ N : Extension preduals₁ preduals₂ A.ι F,
      ∃! e : E.functor ≅ N.functor, (∀ X, IsUnitary (e.hom.app X)) ∧
        ∀ X, E.restriction.hom.app X ≫ e.hom.app X.obj = N.restriction.hom.app X := by
  obtain ⟨E⟩ := CauchyLift.exists_extension (normalOn A h) g c
  exact ⟨E, fun N => E.existsUnique_comparison N g⟩

variable [MonoidalCategory C] [BraidedCategory C] [A.IsMonoidal]
  [MonoidalCategory D] [BraidedCategory D] [F.Braided]

/-- A normal braided extension with unitary product, unit, and restriction maps. -/
structure BraidedExtension (preduals₁ : Presentation C) (preduals₂ : Presentation D)
    (A : ObjectProperty C) [A.IsMonoidal] (F : A.FullSubcategory ⥤ D) [F.Braided]
    extends Extension preduals₁ preduals₂ A.ι F where
  [braided : functor.Braided]
  unitary_unit : IsUnitary (ε functor)
  unitary_product : ∀ X Y, IsUnitary (μ functor X Y)
  monoidal : restriction.hom.IsMonoidal

attribute [instance] BraidedExtension.braided

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [MonoidalPreadditive D] [MonoidalLinear ℂ D]

set_option maxHeartbeats 600000

omit [F.Additive] [F.Linear ℂ] [F.PreservesDagger] in
theorem lift_braided (g : Generates.{w} A.ι) (tensorAction : preduals₁.TensorAction) (t : preduals₂.TensorAction)
    (u : IsUnitary (ε F)) (m : ∀ X Y, IsUnitary (μ F X Y)) (E : Extension preduals₁ preduals₂ A.ι F) :
    ∃ b : E.functor.Braided, letI := b
      IsUnitary (ε E.functor) ∧ (∀ X Y, IsUnitary (μ E.functor X Y)) ∧
        E.restriction.hom.IsMonoidal := by
  let b := Functor.Monoidal.transport E.restriction
  let := Functor.Monoidal.natTransIsMonoidal_of_transport E.restriction
  let br := Functor.LaxBraided.ofNatIso E.restriction
  let : (A.ι ⋙ E.functor).Braided := { toMonoidal := b, braided := br.braided }
  have hi (X) : IsUnitary (E.restriction.inv.app X) := by
    change IsUnitary (E.restriction.app X).inv
    rw [← (E.restriction.app X).dagger_hom_eq_inv_of_isUnitary (E.unitary X)]
    exact (E.unitary X).dagger
  have hu : IsUnitary (ε (A.ι ⋙ E.functor)) := u.comp (E.unitary _)
  have hm (X Y) : IsUnitary (μ (A.ι ⋙ E.functor) X Y) :=
    (isUnitary_tensorHom t.adjoint (hi X) (hi Y)).comp ((m X Y).comp (E.unitary _))
  obtain ⟨B, hB, hM, eu, em⟩ := extend_braided g E.normal tensorAction t hu hm
  exact ⟨B, hB, hM, restriction_monoidal E.restriction eu em⟩

end WStar.FullSubcategory
