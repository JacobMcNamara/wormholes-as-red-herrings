module
public import Mathlib

/-!
# Matrices amplified by label dimensions

An entry is copied between equal coordinate numbers. Multiplication is preserved
when the right factor has support only between labels of equal dimensions.
-/
@[expose] public noncomputable section
open scoped BigOperators
namespace Wormholes

variable {I J K : Type*}

/-- Copy matrix entries between equal coordinate numbers in finite blocks. -/
def amplifyMatrix (d : I → ℕ) (e : J → ℕ) (M : Matrix J I ℂ) :
    Matrix (Σ j, Fin (e j)) (Σ i, Fin (d i)) ℂ :=
  fun q p => if q.2.val = p.2.val then M q.1 p.1 else 0

@[simp] theorem amplifyMatrix_apply (d : I → ℕ) (e : J → ℕ)
    (M : Matrix J I ℂ) (q : Σ j, Fin (e j)) (p : Σ i, Fin (d i)) :
    amplifyMatrix d e M q p = if q.2.val = p.2.val then M q.1 p.1 else 0 := rfl

@[simp] theorem amplifyMatrix_conjTranspose (d : I → ℕ) (e : J → ℕ)
    (M : Matrix J I ℂ) :
    (amplifyMatrix d e M).conjTranspose = amplifyMatrix e d M.conjTranspose := by
  ext p q
  simp only [Matrix.conjTranspose_apply, amplifyMatrix_apply]
  by_cases h : q.2.val = p.2.val
  · rw [ite_eq_left h, ite_eq_left h.symm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    exact star_zero _

@[simp] theorem amplifyMatrix_one [DecidableEq I] (d : I → ℕ) :
    amplifyMatrix d d (1 : Matrix I I ℂ) = 1 := by
  classical
  ext ⟨i, p⟩ ⟨j, q⟩
  by_cases h : i = j
  · subst j
    by_cases hpq : p = q
    · subst q
      simp [amplifyMatrix]
    · have hv : p.val ≠ q.val := fun hv => hpq (Fin.ext hv)
      simp [amplifyMatrix, hpq, hv]
  · simp [amplifyMatrix, h]

/-- Action of an amplified matrix, written without the dependent coordinate sum. -/
theorem amplifyMatrix_mulVec [Fintype I] (d : I → ℕ) (e : J → ℕ)
    (M : Matrix J I ℂ) (x : (Σ i, Fin (d i)) → ℂ) (q : Σ j, Fin (e j)) :
    (amplifyMatrix d e M).mulVec x q =
      ∑ i, if hz : q.2.val < d i then M q.1 i * x ⟨i, ⟨q.2.val, hz⟩⟩ else 0 := by
  classical
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma, amplifyMatrix_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : q.2.val < d i
  · rw [dite_eq_left h]
    let k : Fin (d i) := ⟨q.2.val, h⟩
    rw [Fintype.sum_eq_single k]
    · simp [k]
    · intro a ha
      have hva : q.2.val ≠ a.val := fun hval => ha (Fin.ext hval.symm)
      simp [hva]
  · rw [dite_eq_right h]
    apply Finset.sum_eq_zero
    intro a _
    have hva : q.2.val ≠ a.val := fun hval => h (hval ▸ a.isLt)
    simp [hva]

/-- The support condition ensures every contributing middle block has the
coordinate required by the right-hand block. -/
theorem amplifyMatrix_mul [Fintype J] (d : I → ℕ) (e : J → ℕ) (f : K → ℕ)
    (M : Matrix J I ℂ) (N : Matrix K J ℂ)
    (hM : ∀ j i, d i ≠ e j → M j i = 0) :
    amplifyMatrix d f (N * M) = amplifyMatrix e f N * amplifyMatrix d e M := by
  classical
  ext q p
  change (if q.2.val = p.2.val then ∑ j, N q.1 j * M j p.1 else 0) =
    (amplifyMatrix e f N).mulVec (fun t => amplifyMatrix d e M t p) q
  rw [amplifyMatrix_mulVec]
  by_cases hqp : q.2.val = p.2.val
  · rw [ite_eq_left hqp]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hdim : d p.1 = e j
    · have hq : q.2.val < e j := by rw [hqp, ← hdim]; exact p.2.isLt
      rw [dite_eq_left hq]
      simp only [amplifyMatrix_apply, hqp, ite_true]
    · simp [hM j p.1 hdim, amplifyMatrix]
  · rw [ite_eq_right hqp]
    symm
    apply Finset.sum_eq_zero
    intro j _
    split_ifs <;> simp_all [amplifyMatrix]

@[simp] theorem amplifyMatrix_trace [Fintype I] (d : I → ℕ) (M : Matrix I I ℂ) :
    (amplifyMatrix d d M).trace = ∑ i, M i i * (d i : ℂ) := by
  simp [Matrix.trace, Matrix.diag, Fintype.sum_sigma, amplifyMatrix, mul_comm]

end Wormholes
