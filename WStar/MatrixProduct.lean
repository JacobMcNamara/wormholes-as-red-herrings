module

public import WStar.OrthogonalSum
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Matrix products over finite intermediate sums
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti

namespace WStar.IsOrthogonalSum

variable {C : Type*} [Category* C] [Preadditive C] [DaggerCategory C]
  {ι κ σ : Type*} {X : ι → C} {Y : κ → C} {Z : σ → C} {S T U : C}
  (u : ∀ i, X i ⟶ S) (v : ∀ j, Y j ⟶ T) (w : ∀ k, Z k ⟶ U)

/-- The entries of a product with a finite intermediate projection. -/
theorem entry_partial_comp (f : S ⟶ T) (g : T ⟶ U) (t : Finset κ) (i : ι) (k : σ) :
    entry u w (f ≫ partialRange v t ≫ g) i k =
      ∑ j ∈ t, entry u v f i j ≫ entry v w g j k := by
  simp only [entry, partialRange, Category.assoc, Preadditive.comp_sum, Preadditive.sum_comp]

theorem dagger_finiteMatrix [DaggerPreadditive C]
    (a : ∀ i j, X i ⟶ Y j) (s : Finset ι) (t : Finset κ) :
    dagger (finiteMatrix u v a s t) =
      finiteMatrix v u (fun j i => dagger (a i j)) t s := by
  rw [finiteMatrix, finiteMatrix, ← daggerAddEquiv_apply, map_sum]
  conv_rhs => rw [Finset.sum_comm]
  simp only [map_sum, daggerAddEquiv_apply, dagger_comp, dagger_dagger, Category.assoc]

variable {v} (hv : IsOrthogonalSum v)

include hv in
/-- Multiplication of finite rectangles with a common middle set. -/
theorem finiteMatrix_comp (a : ∀ i j, X i ⟶ Y j) (b : ∀ j k, Y j ⟶ Z k)
    (s : Finset ι) (t : Finset κ) (r : Finset σ) :
    finiteMatrix u v a s t ≫ finiteMatrix v w b t r =
      finiteMatrix u w (fun i k => ∑ j ∈ t, a i j ≫ b j k) s r := by
  rw [finiteMatrix, Preadditive.sum_comp]
  conv_rhs => rw [finiteMatrix]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Preadditive.sum_comp]
  conv_rhs => simp only [Preadditive.comp_sum, Preadditive.sum_comp]
  rw [Finset.sum_comm (s := r)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Category.assoc, Category.assoc, hv.inclusion_finiteMatrix w b r hj]
  simp only [Preadditive.comp_sum, Category.assoc]

end WStar.IsOrthogonalSum
