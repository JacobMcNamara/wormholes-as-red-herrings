module

public import WStar.TensorGenerators
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Detecting a monoidal comparison on generating objects

The tensor square of a natural transformation between lax monoidal
functors is determined on a full family of generators by separate
normality of the tensor product and normality of the source functor.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal TauCeti

namespace WStar.Generates

universe w

variable {A C D : Type*} [Category* A] [Category* C] [Category* D]
  [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  [DaggerPreadditive C] [DaggerLinear ℂ C] [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  [Preadditive D] [Linear ℂ D] [DaggerCategory D] [∀ X Y : D, Norm (X ⟶ Y)]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalPreadditive D]
  {I : A ⥤ C} {H K : C ⥤ D} [H.Additive] [H.PreservesDagger]
  [H.LaxMonoidal] [K.LaxMonoidal]
  {preduals₁ : Presentation C} {preduals₂ : Presentation D}
  (g : Generates.{w} I) (h : preduals₁.Normal preduals₂ H) (t : preduals₂.TensorAction)

include g h t in
theorem isMonoidal (e : H ⟶ K) (u : ε H ≫ e.app (𝟙_ C) = ε K)
    (m : ∀ A B, μ H (I.obj A) (I.obj B) ≫ e.app (I.obj A ⊗ I.obj B) =
      (e.app (I.obj A) ⊗ₘ e.app (I.obj B)) ≫ μ K (I.obj A) (I.obj B)) :
    e.IsMonoidal where
  unit := u
  tensor X Y := by
    apply g.tensor_ext h t X Y
    intro A B f r
    rw [μ_natural_assoc, e.naturality, tensorHom_comp_tensorHom_assoc, e.naturality,
      e.naturality, ← tensorHom_comp_tensorHom_assoc, μ_natural, ← Category.assoc, m,
      Category.assoc]

end WStar.Generates
