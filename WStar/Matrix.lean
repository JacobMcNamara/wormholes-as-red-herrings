module

public import WStar.OrthogonalSum
public import WStar.WeakCompact
public import TauCeti.Analysis.CStarAlgebra.Category.Basic

/-!
# Bounded matrices between orthogonal sums

Only the hom space between the two sums needs a chosen predual.
Weak-star closedness of the entry equations suffices for existence.
In an operator realization this follows from normality of composition.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti

namespace WStar.IsOrthogonalSum

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
  [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
  [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
  {ι κ : Type*} {X : ι → C} {Y : κ → C} {S T : C}
  {u : ∀ i, X i ⟶ S} {v : ∀ j, Y j ⟶ T}
  (hu : IsOrthogonalSum u) (hv : IsOrthogonalSum v)

include hu in
/-- A finite orthogonal sum of range projections is contractive. -/
theorem partial_norm_le (s : Finset ι) : ‖partialRange u s‖ ≤ 1 := by
  obtain ⟨hi, hs⟩ := hu.partial_projection s
  exact IsStarProjection.norm_le (End.of (partialRange u s)) ⟨End.ext hi, End.ext hs⟩

include hu hv

/-- Compressing an arrow to a finite rectangle cannot increase its norm. -/
theorem finiteMatrix_entries_norm_le (f : S ⟶ T) (s : Finset ι) (t : Finset κ) :
    ‖finiteMatrix u v (entry u v f) s t‖ ≤ ‖f‖ := by
  rw [finiteMatrix_entries]
  refine (CStarCategory.norm_comp_le _ _).trans ?_
  refine (mul_le_of_le_one_left (CStarCategory.norm_nonneg _) (hu.partial_norm_le s)).trans ?_
  exact (CStarCategory.norm_comp_le _ _).trans
    (mul_le_of_le_one_right (CStarCategory.norm_nonneg f) (hv.partial_norm_le t))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  (e : (S ⟶ T) ≃ₗ[ℂ] StrongDual ℂ E) (he : ∀ f, ‖e f‖ = ‖f‖)
  (a : ∀ i j, X i ⟶ Y j)
  (hc : ∀ i j, IsClosed {φ : WeakDual ℂ E |
    entry u v (e.symm (WeakDual.toStrongDual φ)) i j = a i j})

include he hc

/-- An arrow with prescribed matrix and norm bound exists exactly when every
finite rectangle, extended by zero, satisfies that bound. Such an arrow is unique. -/
theorem matrix_criterion (M : ℝ) :
    (∃! f : S ⟶ T, ‖f‖ ≤ M ∧ ∀ i j, entry u v f i j = a i j) ↔
    ∀ s t, ‖finiteMatrix u v a s t‖ ≤ M := by
  constructor
  · rintro ⟨f, ⟨hf, ha⟩, _⟩ s t
    have heq : entry u v f = a := funext fun i => funext (ha i)
    rw [← heq]
    exact (hu.finiteMatrix_entries_norm_le hv f s t).trans hf
  · intro h
    obtain ⟨f, hf, ha⟩ := WStar.exists_of_finite_rectangles e he
      (fun i j g => entry u v g i j = a i j) hc (fun p => finiteMatrix u v a p.1 p.2)
      (fun p => h p.1 p.2) (fun _ _ _ _ hi hj => hu.entry_finiteMatrix hv a hi hj)
    exact ⟨f, ⟨hf, ha⟩, fun g hg => hu.entry_ext hv fun i j => (hg.2 i j).trans (ha i j).symm⟩

end WStar.IsOrthogonalSum
