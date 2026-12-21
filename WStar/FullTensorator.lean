module

public import WStar.FullSubcategory
public import WStar.TensoratorExtension
public import WStar.TensoratorCoherence

/-!
# Extending the braided structure from a full subcategory

The strict inclusion of a full monoidal subcategory identifies
the generator equations with the four ordinary functor equations.
The ambient tensorator and all of its coherence laws follow from
generation and separate normality.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal TauCeti

namespace WStar.FullSubcategory

universe w

variable {C D : Type*} [Category* C] [Category* D]
  [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  [DaggerPreadditive C] [DaggerLinear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  [Preadditive D] [Linear ℂ D] [DaggerCategory D]
  [DaggerPreadditive D] [DaggerLinear ℂ D] [∀ X Y : D, Norm (X ⟶ Y)] [CStarCategory D]
  [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [MonoidalCategory D] [BraidedCategory D] [MonoidalPreadditive D] [MonoidalLinear ℂ D]
  {A : ObjectProperty C} [A.IsMonoidal]
  {preduals₁ : Presentation C} {preduals₂ : Presentation D}
  {H : C ⥤ D} [H.Additive] [H.Linear ℂ] [H.PreservesDagger]

set_option maxHeartbeats 500000

/-- A unitary braided structure on the restriction of a normal linear
dagger functor extends to the entire category. -/
theorem extend_braided (g : Generates.{w} A.ι) (h : preduals₁.Normal preduals₂ H)
    (tensorAction : preduals₁.TensorAction) (t : preduals₂.TensorAction) [(A.ι ⋙ H).Braided]
    (hu : IsUnitary (ε (A.ι ⋙ H))) (hm : ∀ X Y, IsUnitary (μ (A.ι ⋙ H) X Y)) :
    let e := ε (A.ι ⋙ H)
    let u := μ (A.ι ⋙ H)
    ∃ b : H.Braided, letI := b
      IsUnitary (ε H) ∧ (∀ X Y, IsUnitary (μ H X Y)) ∧ ε H = e ∧
        ∀ X Y, μ H X.obj Y.obj = u X Y := by
  obtain ⟨m, em⟩ := g.extend_tensorator h tensorAction t (μ (A.ι ⋙ H)) hm
    (fun {_ _ _ _} f r => μ_natural (A.ι ⋙ H) f r)
  let e : 𝟙_ D ≅ H.obj (𝟙_ C) := Functor.Monoidal.εIso (A.ι ⋙ H)
  have l (X : A.FullSubcategory) : m.UnitLeft e X.obj := by
    unfold Tensorator.UnitLeft
    rw [show (m.app (𝟙_ C) X.obj).hom = _ from em (𝟙_ A.FullSubcategory) X]
    exact left_unitality_inv (A.ι ⋙ H) X
  have r (X : A.FullSubcategory) : m.UnitRight e X.obj := by
    unfold Tensorator.UnitRight
    rw [show (m.app X.obj (𝟙_ C)).hom = _ from em X (𝟙_ A.FullSubcategory)]
    exact right_unitality_inv (A.ι ⋙ H) X
  have a (X Y V : A.FullSubcategory) : m.Assoc (A.ι.obj X) (A.ι.obj Y) (A.ι.obj V) := by
    unfold Tensorator.Assoc
    rw [em, em Y V,
      show (m.app (A.ι.obj X ⊗ A.ι.obj Y) (A.ι.obj V)).hom = _ from em (X ⊗ Y) V,
      show (m.app (A.ι.obj X) (A.ι.obj Y ⊗ A.ι.obj V)).hom = _ from em X (Y ⊗ V)]
    exact associativity (A.ι ⋙ H) X Y V
  have b (X Y : A.FullSubcategory) : m.Swap (A.ι.obj X) (A.ι.obj Y) := by
    unfold Tensorator.Swap
    rw [em, em]
    exact (Functor.LaxBraided.braided (F := A.ι ⋙ H) X Y).symm
  let c : H.Braided := {
    toMonoidal := (m.monoidalOfGenerators g h e t l r a).toMonoidal
    braided := fun X Y => Eq.symm (m.swap_of_generators g h t b X Y) }
  exact ⟨c, hu, m.unitary, rfl, em⟩

end WStar.FullSubcategory
