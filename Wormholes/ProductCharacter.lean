module

public import Wormholes.CharacterDiagrams

/-!
# Products of matrix characters

The matrix on a finite dependent product has entries given by the product
of the component entries. It preserves products and adjoints, and its trace
is the product of the component traces.
-/

@[expose] public noncomputable section

open Matrix
open scoped Classical

namespace Wormholes

variable {I : Type*} [Fintype I] {E : I → Type*}

/-- The matrix obtained by taking the product of the component matrix entries. -/
def piMatrix (M : ∀ i, Matrix (E i) (E i) ℂ) :
    Matrix (∀ i, E i) (∀ i, E i) ℂ :=
  fun x y => ∏ i, M i (x i) (y i)

theorem piMatrix_one : piMatrix (fun i => (1 : Matrix (E i) (E i) ℂ)) = 1 := by
  ext x y
  simp only [piMatrix, Matrix.one_apply, Fintype.prod_ite_zero,
    Finset.prod_const_one, ← funext_iff]

theorem piMatrix_adjoint (M : ∀ i, Matrix (E i) (E i) ℂ) :
    (piMatrix M)ᴴ = piMatrix (fun i => (M i)ᴴ) := by
  ext x y
  simp only [piMatrix, Matrix.conjTranspose_apply, star_prod]

variable [∀ i, Fintype (E i)]

theorem piMatrix_mul (M N : ∀ i, Matrix (E i) (E i) ℂ) :
    piMatrix (fun i => M i * N i) = piMatrix M * piMatrix N := by
  ext x y
  simp only [piMatrix, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro z _
  exact Finset.prod_mul_distrib

theorem piMatrix_trace (M : ∀ i, Matrix (E i) (E i) ℂ) :
    (piMatrix M).trace = ∏ i, (M i).trace := by
  exact (Fintype.prod_sum (fun i z => M i z z)).symm

namespace CommonCharacter

variable {C G : I → Type*} [∀ i, Fintype (C i)] [∀ i, Group (G i)]
  {L : ∀ i, G i → Matrix (E i) (E i) ℂ}
  {R : ∀ i, G i → Matrix (C i) (C i) ℂ}

/-- Equal characters remain equal under finite products of representations. -/
theorem pi (h : ∀ i, CommonCharacter (L i) (R i)) :
    CommonCharacter
      (fun g : ∀ i, G i => piMatrix (fun i => L i (g i)))
      (fun g : ∀ i, G i => piMatrix (fun i => R i (g i))) := by
  constructor
  · ext x y
    simp only [piMatrix, Pi.one_apply, fun i => (h i).one_left, Matrix.one_apply,
      Fintype.prod_ite_zero, Finset.prod_const_one, ← funext_iff]
    split_ifs <;> rfl
  · ext x y
    simp only [piMatrix, Pi.one_apply, fun i => (h i).one_right, Matrix.one_apply,
      Fintype.prod_ite_zero, Finset.prod_const_one, ← funext_iff]
    split_ifs <;> rfl
  · intro g k
    simpa only [Pi.mul_apply, fun i => (h i).mul_left] using
      piMatrix_mul (fun i => L i (g i)) (fun i => L i (k i))
  · intro g k
    simpa only [Pi.mul_apply, fun i => (h i).mul_right] using
      piMatrix_mul (fun i => R i (g i)) (fun i => R i (k i))
  · intro g
    simpa only [Pi.inv_apply, fun i => (h i).star_left] using
      piMatrix_adjoint (fun i => L i (g i))
  · intro g
    simpa only [Pi.inv_apply, fun i => (h i).star_right] using
      piMatrix_adjoint (fun i => R i (g i))
  · intro g
    simp only [piMatrix_trace, fun i => (h i).trace]

end CommonCharacter

end Wormholes
