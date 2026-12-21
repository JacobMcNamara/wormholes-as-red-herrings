module

public import Wormholes.PermutationInsertion
public import Wormholes.WordFixedInsertion

/-!
# Permutations acting on finite words

Permutation matrices act by precomposition on words. Their traces count
fixed words, and insertion either creates a free letter or forces its value.
-/

@[expose] public noncomputable section

open Matrix

namespace Wormholes

/-- The matrix of precomposition by a permutation on words of length `n`. -/
def wordMatrix (d n : ℕ) (σ : Equiv.Perm (Fin n)) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  fun x y => if x ∘ σ = y then 1 else 0

theorem wordMatrix_one (d n : ℕ) : wordMatrix d n 1 = 1 := by
  classical
  ext x y
  simp [wordMatrix, Matrix.one_apply]

theorem wordMatrix_mul (d n : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    wordMatrix d n (σ * τ) = wordMatrix d n σ * wordMatrix d n τ := by
  classical
  ext x y
  simp only [wordMatrix, Matrix.mul_apply]
  rw [Finset.sum_eq_single (x ∘ σ)]
  · simp [Function.comp_def]
    rfl
  · intro z _ hz
    rw [ite_eq_right (Ne.symm hz), zero_mul]
  · simp

theorem wordMatrix_adjoint (d n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (wordMatrix d n σ)ᴴ = wordMatrix d n σ⁻¹ := by
  classical
  ext x y
  have he : y ∘ σ = x ↔ x ∘ (σ⁻¹ : Equiv.Perm (Fin n)) = y := by
    constructor
    · intro h
      funext i
      have hi := congrFun h (σ⁻¹ i)
      simpa using hi.symm
    · intro h
      funext i
      have hi := congrFun h (σ i)
      simpa using hi.symm
  change star (if y ∘ σ = x then (1 : ℂ) else 0) =
    if x ∘ (σ⁻¹ : Equiv.Perm (Fin n)) = y then 1 else 0
  by_cases hx : y ∘ σ = x
  · rw [ite_eq_left hx, ite_eq_left (he.mp hx), star_one]
  · rw [ite_eq_right hx, ite_eq_right (mt he.mpr hx), star_zero]

theorem wordMatrix_empty (d : ℕ) : (wordMatrix d 0 1).trace = 1 := by
  classical
  rw [wordMatrix_one]
  simp

theorem wordMatrix_insert (d n : ℕ) (p : Fin (n + 1))
    (σ : Equiv.Perm (Fin n)) :
    (wordMatrix d (n + 1) (Equiv.Perm.decomposeFin.symm (p, σ))).trace =
      (if p = 0 then (d : ℂ) else 1) * (wordMatrix d n σ).trace :=
  fixedWord_sum_decomposeFin d p σ

end Wormholes
