module

public import WStar.TensorGenerators

/-!
# Unitary tensorators before checking the coherence equations

For a separately normal tensor product, the naturality square in one
variable follows from its values on generators if both sides are
already natural in the other variable.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory TauCeti

namespace WStar

universe w

variable {A C D : Type*} [Category* A] [Category* C] [Category* D]
  [MonoidalCategory C] [MonoidalCategory D] [DaggerCategory D]

/-- A natural unitary family for tensor products. -/
structure Tensorator (H : C ⥤ D) where
  app : ∀ X Y, H.obj X ⊗ H.obj Y ≅ H.obj (X ⊗ Y)
  unitary : ∀ X Y, IsUnitary (app X Y).hom
  natural : ∀ {X Y V W} (f : X ⟶ Y) (r : V ⟶ W),
    (H.map f ⊗ₘ H.map r) ≫ (app Y W).hom = (app X V).hom ≫ H.map (f ⊗ₘ r)

namespace Tensorator

variable {H : C ⥤ D} (m : Tensorator H)

@[reassoc]
theorem natural_left {X Y} (f : X ⟶ Y) (Z) :
    H.map f ▷ H.obj Z ≫ (m.app Y Z).hom = (m.app X Z).hom ≫ H.map (f ▷ Z) := by
  simpa only [H.map_id, tensorHom_id] using m.natural f (𝟙 Z)

@[reassoc]
theorem natural_right (X) {Y Z} (r : Y ⟶ Z) :
    H.obj X ◁ H.map r ≫ (m.app X Z).hom = (m.app X Y).hom ≫ H.map (X ◁ r) := by
  simpa only [H.map_id, id_tensorHom] using m.natural (𝟙 X) r

end Tensorator

variable [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  [DaggerPreadditive C] [DaggerLinear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  [Preadditive D] [Linear ℂ D] [∀ X Y : D, Norm (X ⟶ Y)]
  [MonoidalPreadditive D]
  {I : A ⥤ C} {H : C ⥤ D} [H.Additive] [H.PreservesDagger]
  {preduals₁ : Presentation C} {preduals₂ : Presentation D}
  (g : Generates.{w} I) (h : preduals₁.Normal preduals₂ H) (t : preduals₂.TensorAction)

include g h t

theorem Generates.extend_natural_left {X Y : C} (f : X ⟶ Y)
    (u : ∀ Z, H.obj X ⊗ H.obj Z ⟶ H.obj (X ⊗ Z))
    (v : ∀ Z, H.obj Y ⊗ H.obj Z ⟶ H.obj (Y ⊗ Z))
    (hu : ∀ {Z T} (r : Z ⟶ T), H.obj X ◁ H.map r ≫ u T = u Z ≫ H.map (X ◁ r))
    (hv : ∀ {Z T} (r : Z ⟶ T), H.obj Y ◁ H.map r ≫ v T = v Z ≫ H.map (Y ◁ r))
    (p : ∀ V, H.map f ▷ H.obj (I.obj V) ≫ v (I.obj V) = u (I.obj V) ≫ H.map (f ▷ I.obj V))
    (T : C) : H.map f ▷ H.obj T ≫ v T = u T ≫ H.map (f ▷ T) := by
  let := preservesDagger_tensorLeft t.adjoint (H.obj X)
  apply g.image_ext ((t.left (H.obj X)).comp h) T
  intro V r
  change H.obj X ◁ H.map r ≫ H.map f ▷ H.obj T ≫ v T =
    H.obj X ◁ H.map r ≫ u T ≫ H.map (f ▷ T)
  rw [whisker_exchange_assoc, hv, ← Category.assoc, p, Category.assoc, ← H.map_comp,
    ← Category.assoc (H.obj X ◁ H.map r), hu, Category.assoc, ← H.map_comp, whisker_exchange]

theorem Generates.extend_natural_right {X Y : C} (f : X ⟶ Y)
    (u : ∀ Z, H.obj Z ⊗ H.obj X ⟶ H.obj (Z ⊗ X))
    (v : ∀ Z, H.obj Z ⊗ H.obj Y ⟶ H.obj (Z ⊗ Y))
    (hu : ∀ {Z T} (r : Z ⟶ T), H.map r ▷ H.obj X ≫ u T = u Z ≫ H.map (r ▷ X))
    (hv : ∀ {Z T} (r : Z ⟶ T), H.map r ▷ H.obj Y ≫ v T = v Z ≫ H.map (r ▷ Y))
    (p : ∀ V, H.obj (I.obj V) ◁ H.map f ≫ v (I.obj V) = u (I.obj V) ≫ H.map (I.obj V ◁ f))
    (T : C) : H.obj T ◁ H.map f ≫ v T = u T ≫ H.map (T ◁ f) := by
  let := preservesDagger_tensorRight t.adjoint (H.obj X)
  apply g.image_ext ((t.right (H.obj X)).comp h) T
  intro V r
  change H.map r ▷ H.obj X ≫ H.obj T ◁ H.map f ≫ v T =
    H.map r ▷ H.obj X ≫ u T ≫ H.map (T ◁ f)
  rw [← whisker_exchange_assoc, hv, ← Category.assoc, p, Category.assoc, ← H.map_comp,
    ← Category.assoc (H.map r ▷ H.obj X), hu, Category.assoc, ← H.map_comp, whisker_exchange]

end WStar
