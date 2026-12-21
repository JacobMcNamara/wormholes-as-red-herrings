module

public import Mathlib

/-!
# Matrix blocks indexed by a dependent sum

Slicing a matrix along its dependent index blocks preserves the linear
operations and adjoints. Multiplication sums over intermediate blocks,
and the total trace is the sum of the diagonal block traces.
-/

@[expose] public noncomputable section

open scoped Classical

namespace Wormholes

variable {I : Type*} {V : I → Type*}

/-- The block with row index `i` and column index `j`. -/
def slice (A : Matrix (Σ i, V i) (Σ i, V i) ℂ) (i j : I) : Matrix (V i) (V j) ℂ :=
  fun x y => A ⟨i, x⟩ ⟨j, y⟩

@[simp]
theorem slice_add (A B : Matrix (Σ i, V i) (Σ i, V i) ℂ) (i j : I) :
    slice (A + B) i j = slice A i j + slice B i j := rfl

@[simp]
theorem slice_zero (i j : I) :
    slice (0 : Matrix (Σ i, V i) (Σ i, V i) ℂ) i j = 0 := rfl

@[simp]
theorem slice_smul (c : ℂ) (A : Matrix (Σ i, V i) (Σ i, V i) ℂ) (i j : I) :
    slice (c • A) i j = c • slice A i j := rfl

@[simp]
theorem slice_star (A : Matrix (Σ i, V i) (Σ i, V i) ℂ) (i j : I) :
    slice (star A) i j = (slice A j i).conjTranspose := rfl

@[simp]
theorem slice_one_self (i : I) :
    slice (1 : Matrix (Σ i, V i) (Σ i, V i) ℂ) i i = 1 := by
  ext x y
  simp [slice, Matrix.one_apply]

@[simp]
theorem slice_one_ne {i j : I} (hij : i ≠ j) :
    slice (1 : Matrix (Σ i, V i) (Σ i, V i) ℂ) i j = 0 := by
  ext x y
  change (if (⟨i, x⟩ : Σ i, V i) = ⟨j, y⟩ then (1 : ℂ) else 0) = 0
  exact ite_eq_right (fun h => hij (congrArg Sigma.fst h))

section Finite
variable [Fintype I] [∀ i, Fintype (V i)]

/-- Matrix multiplication is the sum of products across intermediate blocks. -/
theorem slice_mul (A B : Matrix (Σ i, V i) (Σ i, V i) ℂ) (i k : I) :
    slice (A * B) i k = ∑ j, slice A i j * slice B j k := by
  ext x y
  simp [slice, Matrix.mul_apply, Finset.sum_sigma']

/-- The trace is the sum of the traces of the diagonal blocks. -/
theorem trace_slices (A : Matrix (Σ i, V i) (Σ i, V i) ℂ) :
    A.trace = ∑ i, (slice A i i).trace := by
  simp [Matrix.trace, Matrix.diag, slice, Finset.sum_sigma']

end Finite

/-- Assemble a dependent family of blocks into a matrix. -/
def unslice (a : ∀ i j, Matrix (V i) (V j) ℂ) : Matrix (Σ i, V i) (Σ i, V i) ℂ :=
  fun x y => a x.1 y.1 x.2 y.2

@[simp]
theorem slice_unslice (a : ∀ i j, Matrix (V i) (V j) ℂ) (i j : I) :
    slice (unslice a) i j = a i j := rfl

@[simp]
theorem unslice_slice (A : Matrix (Σ i, V i) (Σ i, V i) ℂ) :
    unslice (slice A) = A := rfl

/-- Equality of every block determines the whole matrix. -/
@[ext]
theorem slice_ext {A B : Matrix (Σ i, V i) (Σ i, V i) ℂ}
    (h : ∀ i j, slice A i j = slice B i j) : A = B := by
  funext x y
  exact congrFun (congrFun (h x.1 y.1) x.2) y.2

end Wormholes
