module

public import WStar.ExtensionLift

/-!
# Uniqueness of the normal extension along a generating embedding

Two extensions of the same functor admit a unique comparison over its
restriction. The components arise from the identity between two lifted
resolutions. A one-term resolution checks their prescribed values.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti

namespace WStar.Extension

universe w

variable {A C D : Type*} [Category* A] [Category* C] [Category* D]
  [Preadditive A] [Linear ℂ A] [Preadditive C] [Linear ℂ C] [Preadditive D] [Linear ℂ D]
  [DaggerCategory A] [DaggerCategory C] [DaggerCategory D]
  [DaggerPreadditive A] [DaggerLinear ℂ A] [∀ X Y : A, Norm (X ⟶ Y)] [CStarCategory A]
  [DaggerPreadditive C] [DaggerLinear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  [DaggerPreadditive D] [DaggerLinear ℂ D] [∀ X Y : D, Norm (X ⟶ Y)] [CStarCategory D]
  {I : A ⥤ C} [I.Full] [I.Faithful] [I.Additive] [I.Linear ℂ] [I.PreservesDagger]
  {F : A ⥤ D} [F.Additive] [F.Linear ℂ] [F.PreservesDagger]
  {preduals₁ : Presentation C} {preduals₂ : Presentation D}
  (E otherExtension : Extension preduals₁ preduals₂ I F)

local notation "adj" => TauCeti.dagger

theorem map_single (X : A) :
    (CauchyLift.single.{w} I F preduals₂ X).map (E.lift (Resolution.single I X)) (𝟙 _) =
      E.restriction.hom.app X := by
  let S := CauchyLift.singleSum.{w} I F X
  let R := Resolution.single.{w} I X
  have e : S.map (E.sum R) preduals₂ (𝟙 _) = E.restriction.hom.app X := by
    apply S.hv.entry_ext (E.sum R).hv
    intro i j
    erw [SumPair.entry_map]
    change SumPair.onHom I F X X (𝟙 _ ≫ 𝟙 _ ≫ adj (𝟙 _)) =
      𝟙 _ ≫ E.restriction.hom.app X ≫ adj (E.restriction.hom.app X ≫ E.functor.map (𝟙 _))
    erw [Category.id_comp, Category.id_comp, dagger_id, ← I.map_id, SumPair.onHom_map,
      F.map_id, Category.id_comp, I.map_id, E.functor.map_id,
      Category.comp_id, (E.unitary X).hom_dagger_id]
  rw [CauchyLift.map_def]
  change 𝟙 _ ≫ S.map (E.sum R) preduals₂ (adj (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _) ≫ adj (E.functor.map (𝟙 _)) = _
  erw [dagger_id, Category.id_comp, Category.id_comp, Category.id_comp, E.functor.map_id,
    dagger_id, Category.comp_id, e]

theorem map_restriction (X : A) (R : Resolution.{w} I (I.obj X)) :
    (CauchyLift.single.{w} I F preduals₂ X).map (E.lift R) (𝟙 _) = E.restriction.hom.app X := by
  let S := Resolution.single.{w} I X
  rw [← Category.id_comp (𝟙 (I.obj X)),
    CauchyLift.map_comp _ (E.lift S) _ E.normalOn, E.map_lift, E.functor.map_id,
    Category.comp_id, E.map_single]

variable (g : Generates.{w} I)

/-- Transport the identity through the two lifts of a chosen resolution. -/
def comparison : E.functor ≅ otherExtension.functor :=
  NatIso.ofComponents
    (fun X => (E.lift (Classical.choice (g X))).comparison
      (otherExtension.lift (Classical.choice (g X))) E.normalOn) (by
        intro X Y f
        let R := Classical.choice (g X)
        let S := Classical.choice (g Y)
        simp only [CauchyLift.comparison, IsUnitary.toIso_hom]
        change E.functor.map f ≫ (E.lift S).map (otherExtension.lift S) (𝟙 _) =
          (E.lift R).map (otherExtension.lift R) (𝟙 _) ≫ otherExtension.functor.map f
        rw [← E.map_lift R S, ← otherExtension.map_lift R S, ← CauchyLift.map_comp _ _ _ E.normalOn,
          ← CauchyLift.map_comp _ _ _ E.normalOn, Category.comp_id, Category.id_comp])

theorem comparison_unitary (X : C) : IsUnitary ((E.comparison otherExtension g).hom.app X) := by
  simp only [comparison, NatIso.ofComponents_hom_app, CauchyLift.comparison, IsUnitary.toIso_hom]
  exact (E.lift (Classical.choice (g X))).unitary_map_id (otherExtension.lift (Classical.choice (g X))) E.normalOn

theorem comparison_restriction (X : A) :
    E.restriction.hom.app X ≫ (E.comparison otherExtension g).hom.app (I.obj X) =
      otherExtension.restriction.hom.app X := by
  let R := Classical.choice (g (I.obj X))
  simp only [comparison, NatIso.ofComponents_hom_app, CauchyLift.comparison, IsUnitary.toIso_hom]
  change E.restriction.hom.app X ≫ (E.lift R).map (otherExtension.lift R) (𝟙 _) = _
  erw [← E.map_restriction X R, ← CauchyLift.map_comp _ _ _ E.normalOn,
    Category.id_comp, otherExtension.map_restriction]

include g in
/-- The restriction determines the entire natural isomorphism. -/
theorem existsUnique_comparison :
    ∃! e : E.functor ≅ otherExtension.functor, (∀ X, IsUnitary (e.hom.app X)) ∧
      ∀ X, E.restriction.hom.app X ≫ e.hom.app (I.obj X) = otherExtension.restriction.hom.app X := by
  refine ⟨E.comparison otherExtension g, ⟨E.comparison_unitary otherExtension g, E.comparison_restriction otherExtension g⟩, ?_⟩
  intro e he
  apply Iso.ext
  apply g.nat_ext E.normal
  intro X
  exact (cancel_epi (E.restriction.hom.app X)).mp ((he.2 X).trans
    (E.comparison_restriction otherExtension g X).symm)

end WStar.Extension
