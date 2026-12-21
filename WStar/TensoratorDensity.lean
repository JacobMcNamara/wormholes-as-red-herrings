module

public import WStar.TensorNormal

/-!
# Testing a tensorator square on generating families of arrows

Separate normality enlarges the two families independently. This works
for weak-star total families without any assumption of norm density.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

namespace WStar.Presentation

variable {C D : Type*} [Category* C] [Category* D]
  [Preadditive C] [Linear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)]
  [Preadditive D] [Linear ℂ D] [∀ X Y : D, Norm (X ⟶ Y)]
  {X Y V W : C} {A B : Type*}
  {preduals₁ : Presentation C} {preduals₂ : Presentation D}

/-- Agreement on the family determines normal linear maps into every target hom. -/
def Tests (preduals₁ : Presentation C) (preduals₂ : Presentation D) (a : A → (X ⟶ Y)) : Prop :=
  ∀ {Z T : D} (u v : (X ⟶ Y) →ₗ[ℂ] (Z ⟶ T)),
    (preduals₁.hom X Y).Normal (preduals₂.hom Z T) u → (preduals₁.hom X Y).Normal (preduals₂.hom Z T) v →
      (∀ i, u (a i) = v (a i)) → ∀ f, u f = v f

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear ℂ D]
  {H : C ⥤ D} [H.Additive] [H.Linear ℂ]

theorem Tests.tensorator {a : A → (X ⟶ Y)} {b : B → (V ⟶ W)}
    (ha : preduals₁.Tests preduals₂ a) (hb : preduals₁.Tests preduals₂ b)
    (h : preduals₁.Normal preduals₂ H) (s : preduals₁.TensorNormal) (t : preduals₂.TensorNormal)
    (p : H.obj X ⊗ H.obj V ⟶ H.obj (X ⊗ V))
    (q : H.obj Y ⊗ H.obj W ⟶ H.obj (Y ⊗ W))
    (e : ∀ i j, (H.map (a i) ⊗ₘ H.map (b j)) ≫ q = p ≫ H.map (a i ⊗ₘ b j))
    (f : X ⟶ Y) (g : V ⟶ W) :
    (H.map f ⊗ₘ H.map g) ≫ q = p ≫ H.map (f ⊗ₘ g) := by
  refine ha
    (Linear.rightComp ℂ _ q ∘ₗ tensorWith _ _ (H.map g) ∘ₗ H.mapLinearMap ℂ)
    (Linear.leftComp ℂ _ p ∘ₗ H.mapLinearMap ℂ ∘ₗ tensorWith _ _ g)
    ((preduals₂.postcomp q).comp ((t.tensorWith _ _ _).comp (h X Y)))
    ((preduals₂.precomp p).comp ((h _ _).comp (s.tensorWith X Y _))) (fun i => ?_) f
  exact hb
    (Linear.rightComp ℂ _ q ∘ₗ withTensor _ _ (H.map (a i)) ∘ₗ H.mapLinearMap ℂ)
    (Linear.leftComp ℂ _ p ∘ₗ H.mapLinearMap ℂ ∘ₗ withTensor _ _ (a i))
    ((preduals₂.postcomp q).comp ((t.withTensor _ _ _).comp (h V W)))
    ((preduals₂.precomp p).comp ((h _ _).comp (s.withTensor V W _))) (e i) g

end WStar.Presentation
