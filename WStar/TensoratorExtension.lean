module

public import WStar.Tensorator
public import WStar.UnitaryExtension

/-!
# Extending a unitary tensorator from the generating subcategory

Extend in the second slot and then the first. After each step the
naturality equation in the other variable is recovered by testing
against arrows from generators.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory TauCeti

namespace WStar.Generates

universe w

variable {A C D : Type*} [Category* A] [Category* C] [Category* D]
  [Preadditive A] [Linear ℂ A] [Preadditive C] [Linear ℂ C] [Preadditive D] [Linear ℂ D]
  [DaggerCategory A] [DaggerCategory C] [DaggerCategory D]
  [DaggerPreadditive A] [DaggerLinear ℂ A] [∀ X Y : A, Norm (X ⟶ Y)] [CStarCategory A]
  [DaggerPreadditive C] [DaggerLinear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  [DaggerPreadditive D] [DaggerLinear ℂ D] [∀ X Y : D, Norm (X ⟶ Y)] [CStarCategory D]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear ℂ D]
  {I : A ⥤ C} [I.Full] [I.Faithful] [I.Additive] [I.Linear ℂ] [I.PreservesDagger]
  {H : C ⥤ D} [H.Additive] [H.Linear ℂ] [H.PreservesDagger]
  {preduals₁ : Presentation C} {preduals₂ : Presentation D}
  (g : Generates.{w} I) (h : preduals₁.Normal preduals₂ H) (tensorAction : preduals₁.TensorAction)
    (t : preduals₂.TensorAction)
  (u : ∀ X Y, H.obj (I.obj X) ⊗ H.obj (I.obj Y) ⟶ H.obj (I.obj X ⊗ I.obj Y))
  (hu : ∀ X Y, IsUnitary (u X Y))
  (hn : ∀ {X Y V W} (f : X ⟶ Y) (r : V ⟶ W),
    (H.map (I.map f) ⊗ₘ H.map (I.map r)) ≫ u Y W =
      u X V ≫ H.map (I.map f ⊗ₘ I.map r))

set_option maxHeartbeats 500000

include g h tensorAction t hu hn

private theorem extend_second (X : A) :
    ∃ a : ∀ Y, H.obj (I.obj X) ⊗ H.obj Y ≅ H.obj (I.obj X ⊗ Y),
      (∀ Y, IsUnitary (a Y).hom) ∧
      (∀ V, (a (I.obj V)).hom = u X V) ∧
      ∀ {Y Z} (f : Y ⟶ Z), H.obj (I.obj X) ◁ H.map f ≫ (a Z).hom =
        (a Y).hom ≫ H.map (I.obj X ◁ f) := by
  let := preservesDagger_tensorLeft t.adjoint (H.obj (I.obj X))
  let := preservesDagger_tensorLeft tensorAction.adjoint (I.obj X)
  obtain ⟨e, ⟨he, eq⟩, _⟩ := g.extend_components
    ((t.left (H.obj (I.obj X))).comp h) (h.comp (tensorAction.left (I.obj X))) (u X) (hu X)
      (fun {V W} r => by simpa only [I.map_id, H.map_id, id_tensorHom] using! hn (𝟙 X) r)
  exact ⟨e.app, he, eq, fun {_ _} f => e.hom.naturality f⟩

/-- A unitary product comparison on the generators extends to all objects. -/
theorem extend_tensorator :
    ∃ m : Tensorator H, ∀ X Y, (m.app (I.obj X) (I.obj Y)).hom = u X Y := by
  choose a ha ea na using g.extend_second h tensorAction t u hu hn
  have ha' {X Y : A} (f : X ⟶ Y) (Z : C) :
      H.map (I.map f) ▷ H.obj Z ≫ (a Y Z).hom =
        (a X Z).hom ≫ H.map (I.map f ▷ Z) := by
    apply g.extend_natural_left h t (I.map f)
      (fun W => (a X W).hom) (fun W => (a Y W).hom) (na X) (na Y) _ Z
    intro V
    rw [ea, ea]
    simpa only [I.map_id, H.map_id, tensorHom_id] using hn f (𝟙 V)
  have first (Z : C) :
      ∃ b : ∀ X, H.obj X ⊗ H.obj Z ≅ H.obj (X ⊗ Z),
        (∀ X, IsUnitary (b X).hom) ∧
        (∀ X, (b (I.obj X)).hom = (a X Z).hom) ∧
        ∀ {X Y} (f : X ⟶ Y), H.map f ▷ H.obj Z ≫ (b Y).hom = (b X).hom ≫ H.map (f ▷ Z) := by
    let := preservesDagger_tensorRight t.adjoint (H.obj Z)
    let := preservesDagger_tensorRight tensorAction.adjoint Z
    obtain ⟨e, ⟨he, eq⟩, _⟩ := g.extend_components
      ((t.right (H.obj Z)).comp h) (h.comp (tensorAction.right Z)) (fun X => (a X Z).hom)
      (fun X => ha X Z) (fun {_ _} f => ha' f Z)
    exact ⟨e.app, he, eq, fun {_ _} f => e.hom.naturality f⟩
  choose b hb eb nb using first
  have hb' {Y Z : C} (r : Y ⟶ Z) (X : C) :
      H.obj X ◁ H.map r ≫ (b Z X).hom = (b Y X).hom ≫ H.map (X ◁ r) := by
    apply g.extend_natural_right h t r
      (fun W => (b Y W).hom) (fun W => (b Z W).hom) (nb Y) (nb Z) _ X
    intro V
    rw [eb, eb]
    exact na V r
  refine ⟨⟨fun X Y => b Y X, fun X Y => hb Y X, ?_⟩,
    fun X Y => (eb (I.obj Y) X).trans (ea X Y)⟩
  intro X Y V W f r
  rw [tensorHom_def, Category.assoc, hb', ← Category.assoc, nb, Category.assoc,
    ← H.map_comp, tensorHom_def]

end WStar.Generates
