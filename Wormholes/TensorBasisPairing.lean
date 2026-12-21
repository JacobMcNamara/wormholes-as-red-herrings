module

public import Wormholes.TensorBasisTranspose

/-!
# Frobenius reciprocity in a tensor product basis

Moving the first output index to the input gives an invertible
rearrangement of the matrix entries. In a matrix coefficient on
product vectors the corresponding factor is conjugated.
-/

@[expose] public noncomputable section

open Matrix
open scoped Classical

namespace Wormholes

/-- Coordinates of a tensor product, with the first index written separately. -/
def tensorVector (d n : ℕ) (v : Fin d → ℂ) (a : (Fin n → Fin d) → ℂ) :
    (Fin (n + 1) → Fin d) → ℂ :=
  fun x => v (x 0) * a (fun k => x k.succ)

@[simp]
theorem tensorVector_cons (d n : ℕ) (v : Fin d → ℂ) (a : (Fin n → Fin d) → ℂ)
    (i : Fin d) (x : Fin n → Fin d) :
    tensorVector d n v a (Fin.cons i x) = v i * a x := by
  simp only [tensorVector, Fin.cons_zero, Fin.cons_succ]

/-- Passing the first output factor to the dual input conjugates its coordinates. -/
theorem dualizeFirstIndex_vector (d n : ℕ)
    (M : Matrix (Fin (n + 1) → Fin d) (Fin (n + 1) → Fin d) ℂ)
    (a : (Fin n → Fin d) → ℂ) (b : (Fin (n + 1) → Fin d) → ℂ) (v : Fin d → ℂ) :
    star (tensorVector d n v a) ⬝ᵥ M.mulVec b =
      star a ⬝ᵥ (dualizeFirstIndex d n M).mulVec (productVector b (star v)) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Fin d)).sum_comp
    (fun x => star (tensorVector d n v a x) * ∑ y, M x y * b y),
    Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, tensorVector_cons, star_mul, Fintype.sum_prod_type,
    productVector, dualizeFirstIndex_apply, Pi.star_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Restore the first output index from the last input index. -/
def undualizeFirstIndex (d n : ℕ) :
    Matrix (Fin n → Fin d) ((Fin (n + 1) → Fin d) × Fin d) ℂ →ₗ[ℂ]
      Matrix (Fin (n + 1) → Fin d) (Fin (n + 1) → Fin d) ℂ where
  toFun N x y := N (Fin.tail x) (y, x 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem undualizeFirstIndex_apply (d n : ℕ)
    (N : Matrix (Fin n → Fin d) ((Fin (n + 1) → Fin d) × Fin d) ℂ)
    (x y : Fin (n + 1) → Fin d) :
    undualizeFirstIndex d n N x y = N (Fin.tail x) (y, x 0) := rfl

@[simp]
theorem undualizeFirstIndex_dualizeFirstIndex (d n : ℕ)
    (M : Matrix (Fin (n + 1) → Fin d) (Fin (n + 1) → Fin d) ℂ) :
    undualizeFirstIndex d n (dualizeFirstIndex d n M) = M := by
  ext x y
  simp only [undualizeFirstIndex_apply, dualizeFirstIndex_apply, Fin.cons_self_tail]

@[simp]
theorem dualizeFirstIndex_undualizeFirstIndex (d n : ℕ)
    (N : Matrix (Fin n → Fin d) ((Fin (n + 1) → Fin d) × Fin d) ℂ) :
    dualizeFirstIndex d n (undualizeFirstIndex d n N) = N := by
  ext x ⟨y, i⟩
  simp only [dualizeFirstIndex_apply, undualizeFirstIndex_apply, Fin.tail_cons, Fin.cons_zero]

/-- The linear equivalence on matrices in the tensor product basis. -/
def dualizeFirstIndexEquiv (d n : ℕ) :
    Matrix (Fin (n + 1) → Fin d) (Fin (n + 1) → Fin d) ℂ ≃ₗ[ℂ]
      Matrix (Fin n → Fin d) ((Fin (n + 1) → Fin d) × Fin d) ℂ :=
  { dualizeFirstIndex d n with
    invFun := undualizeFirstIndex d n
    left_inv := undualizeFirstIndex_dualizeFirstIndex d n
    right_inv := dualizeFirstIndex_undualizeFirstIndex d n }

@[simp]
theorem dualizeFirstIndexEquiv_apply (d n : ℕ)
    (M : Matrix (Fin (n + 1) → Fin d) (Fin (n + 1) → Fin d) ℂ) :
    dualizeFirstIndexEquiv d n M = dualizeFirstIndex d n M := rfl

@[simp]
theorem dualizeFirstIndexEquiv_symm_apply (d n : ℕ)
    (N : Matrix (Fin n → Fin d) ((Fin (n + 1) → Fin d) × Fin d) ℂ) :
    (dualizeFirstIndexEquiv d n).symm N = undualizeFirstIndex d n N := rfl

theorem dualizeFirstIndex_surjective (d n : ℕ) : Function.Surjective (dualizeFirstIndex d n) :=
  (dualizeFirstIndexEquiv d n).surjective

theorem dualizeFirstIndex_injective (d n : ℕ) : Function.Injective (dualizeFirstIndex d n) :=
  (dualizeFirstIndexEquiv d n).injective

end Wormholes
