module

public import WStar.NormalFunctor
public import WStar.OrthogonalSum
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Automatic normality for maps out of finite-dimensional morphism spaces

A finite orthogonal decomposition reduces finite dimensionality of
the morphism space to that of its matrix entries. Every linear map
from this space is weak-star continuous for the given preduals.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti

namespace WStar

variable {C D : Type*} [Category* C] [Category* D]
  [Preadditive C] [Linear ℂ C] [Preadditive D] [Linear ℂ D]

theorem IsOrthogonalSum.finiteDimensional_hom [DaggerCategory C]
    {ι κ : Type*} [Finite ι] [Finite κ]
    {X : ι → C} {Y : κ → C} {S T : C}
    {u : ∀ i, X i ⟶ S} {v : ∀ j, Y j ⟶ T}
    (hu : IsOrthogonalSum u) (hv : IsOrthogonalSum v)
    (h : ∀ i j, FiniteDimensional ℂ (X i ⟶ Y j)) : FiniteDimensional ℂ (S ⟶ T) := by
  let L : (S ⟶ T) →ₗ[ℂ] (∀ i j, X i ⟶ Y j) :=
    LinearMap.pi fun i => LinearMap.pi fun j =>
      Linear.leftComp ℂ _ (u i) ∘ₗ Linear.rightComp ℂ _ (dagger (v j))
  exact FiniteDimensional.of_injective L
    (fun _ _ e => hu.entry_ext hv fun i j => congrFun (congrFun e i) j)

theorem Duality.normal_of_finite {A B : Type*} [AddCommGroup A] [Module ℂ A] [Norm A]
    [AddCommGroup B] [Module ℂ B] [Norm B] [FiniteDimensional ℂ A]
    (P : Duality A) (Q : Duality B) (f : A →ₗ[ℂ] B) : P.Normal Q f := by
  let := FiniteDimensional.of_surjective P.weak.toLinearMap P.weak.surjective
  exact (Q.weak.toLinearMap ∘ₗ f ∘ₗ P.weak.symm.toLinearMap).continuous_of_finiteDimensional

theorem Presentation.normal_of_finite [∀ X Y : C, Norm (X ⟶ Y)]
    [∀ X Y : D, Norm (X ⟶ Y)] (preduals₁ : Presentation C) (preduals₂ : Presentation D)
    (F : C ⥤ D) [F.Additive] [F.Linear ℂ]
    (h : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)) :
    preduals₁.Normal preduals₂ F :=
  fun X Y => (preduals₁.hom X Y).normal_of_finite (preduals₂.hom _ _) (F.mapLinearMap ℂ)

end WStar
