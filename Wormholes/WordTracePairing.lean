module

public import Wormholes.WordPadding
public import Wormholes.WordPartialTrace

/-!
# Trace pairing for padding and partial trace on word matrices

Separating a word into its first letter and its tail identifies padding
with a diagonal block matrix. Summing the leading diagonal blocks is
its adjoint operation for the matrix trace pairing.
-/

@[expose] public noncomputable section

open scoped Classical
open Matrix

namespace Wormholes

private theorem sum_word_cons (d n : ℕ) {A : Type*} [AddCommMonoid A]
    (f : (Fin (n + 1) → Fin d) → A) :
    ∑ x, f x = ∑ i, ∑ x, f (Fin.cons i x) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Fin d)).sum_comp f,
    Fintype.sum_prod_type]
  rfl

private theorem trace_word_diagonal_blocks (d n : ℕ)
    (M : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (A N : Matrix (Fin (n + 1) → Fin d) (Fin (n + 1) → Fin d) ℂ)
    (hA : ∀ i j x y, A (Fin.cons i x) (Fin.cons j y) = if i = j then M x y else 0) :
    (A * N).trace =
      (M * Matrix.of (fun x y => ∑ i : Fin d, N (Fin.cons i x) (Fin.cons i y))).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum]
  rw [sum_word_cons d n]
  simp_rw [sum_word_cons d n, hA]
  simp only [ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]

/-- Padding and partial trace are adjoint for the bilinear trace pairing. -/
theorem wordPad_trace (d n : ℕ)
    (M : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (N : Matrix (Fin (n + 1) → Fin d) (Fin (n + 1) → Fin d) ℂ) :
    (wordPad d n M * N).trace = (M * wordPartial d n N).trace :=
  trace_word_diagonal_blocks d n M (wordPad d n M) N (wordPad_cons d n M)

/-- Padding and partial trace are adjoint for the Hermitian trace pairing. -/
theorem wordPad_pairing (d n : ℕ)
    (M : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (N : Matrix (Fin (n + 1) → Fin d) (Fin (n + 1) → Fin d) ℂ) :
    ((wordPad d n M)ᴴ * N).trace = (Mᴴ * wordPartial d n N).trace := by
  apply trace_word_diagonal_blocks d n Mᴴ (wordPad d n M)ᴴ N
  intro i j x y
  rw [Matrix.conjTranspose_apply, wordPad_cons]
  by_cases hij : i = j
  · subst j
    simp only [ite_true, Matrix.conjTranspose_apply]
  · simp only [hij, Ne.symm hij, ite_false, star_zero]

/-- Partial trace commutes with conjugate transpose. -/
theorem wordPartial_conjTranspose (d n : ℕ)
    (N : Matrix (Fin (n + 1) → Fin d) (Fin (n + 1) → Fin d) ℂ) :
    wordPartial d n Nᴴ = (wordPartial d n N)ᴴ := by
  ext x y
  simp only [wordPartial_apply, Matrix.conjTranspose_apply, star_sum]

end Wormholes
