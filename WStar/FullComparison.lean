module

public import WStar.FullExtension

/-!
# Braided universal property of a generating full subcategory

The unique unitary transformation between extensions is monoidal
because this holds after restriction. In particular the full
subcategory determines the entire braided normal functor.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal TauCeti

namespace WStar.FullSubcategory

universe w

variable {C D : Type*} [Category* C] [Category* D]
  [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  [DaggerPreadditive C] [DaggerLinear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  [Preadditive D] [Linear ℂ D] [DaggerCategory D] [∀ X Y : D, Norm (X ⟶ Y)]
  [MonoidalCategory C] [BraidedCategory C] [MonoidalCategory D] [BraidedCategory D]
  [MonoidalPreadditive D]
  {A : ObjectProperty C} [A.IsMonoidal] {preduals₁ : Presentation C} {preduals₂ : Presentation D}
  {F : A.FullSubcategory ⥤ D} [F.Braided]
  (E N : BraidedExtension preduals₁ preduals₂ A F)

theorem BraidedExtension.monoidal_comparison (g : Generates.{w} A.ι) (t : preduals₂.TensorAction)
    (e : E.functor ⟶ N.functor)
    (he : ∀ X, E.restriction.hom.app X ≫ e.app X.obj = N.restriction.hom.app X) :
    e.IsMonoidal := by
  have hc : (CategoryTheory.Functor.whiskerLeft A.ι e).IsMonoidal := by
    have hw : CategoryTheory.Functor.whiskerLeft A.ι e = E.restriction.inv ≫ N.restriction.hom := by
      apply NatTrans.ext
      funext X
      change e.app X.obj = E.restriction.inv.app X ≫ N.restriction.hom.app X
      rw [← he, Iso.inv_hom_id_app_assoc]
    rw [hw]
    let := E.monoidal
    let := N.monoidal
    infer_instance
  apply g.isMonoidal E.normal t e
  · have h := hc.unit
    rw [restriction_ε, restriction_ε] at h
    exact h
  · intro X Y
    have h := hc.tensor X Y
    rw [restriction_μ, restriction_μ] at h
    exact h

variable [DaggerPreadditive D] [DaggerLinear ℂ D] [CStarCategory D]
  [F.Additive] [F.Linear ℂ] [F.PreservesDagger]

theorem BraidedExtension.existsUnique_comparison (g : Generates.{w} A.ι) (t : preduals₂.TensorAction) :
    ∃! e : E.functor ≅ N.functor, (∀ X, IsUnitary (e.hom.app X)) ∧ e.hom.IsMonoidal ∧
      ∀ X, E.restriction.hom.app X ≫ e.hom.app X.obj = N.restriction.hom.app X := by
  obtain ⟨e, ⟨hu, hr⟩, he⟩ := E.toExtension.existsUnique_comparison N.toExtension g
  exact ⟨e, ⟨hu, E.monoidal_comparison N g t e.hom hr, hr⟩, fun i hi => he i ⟨hi.1, hi.2.2⟩⟩

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C] [MonoidalLinear ℂ D]

theorem universal_braided (g : Generates.{w} A.ι) (tensorAction : preduals₁.TensorAction)
    (t : preduals₂.TensorAction)
    (h : (presentation A preduals₁).Normal preduals₂ F)
    (u : IsUnitary (ε F)) (m : ∀ X Y, IsUnitary (μ F X Y)) (c : IsCauchyComplete.{w} D) :
    ∃ B : BraidedExtension preduals₁ preduals₂ A F, ∀ N : BraidedExtension preduals₁ preduals₂ A F,
      ∃! e : B.functor ≅ N.functor, (∀ X, IsUnitary (e.hom.app X)) ∧ e.hom.IsMonoidal ∧
        ∀ X, B.restriction.hom.app X ≫ e.hom.app X.obj = N.restriction.hom.app X := by
  obtain ⟨E⟩ := CauchyLift.exists_extension (normalOn A h) g c
  obtain ⟨b, hu, hm, he⟩ := lift_braided g tensorAction t u m E
  let B : BraidedExtension preduals₁ preduals₂ A F := {
    toExtension := E
    braided := b
    unitary_unit := hu
    unitary_product := hm
    monoidal := he }
  exact ⟨B, fun N => B.existsUnique_comparison N g t⟩

end WStar.FullSubcategory
