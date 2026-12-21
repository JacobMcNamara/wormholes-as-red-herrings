module

public import Wormholes.MatrixSlices

/-!
# Inserting one matrix block

A single block can be inserted into a matrix indexed by a dependent sum,
with every other block zero. Its trace pairing with an arbitrary matrix
uses precisely the reversed block of that matrix.
-/

@[expose] public noncomputable section

open scoped Classical

namespace Wormholes

variable {I : Type*}

/-- Insert `A` into block `(i,j)` and set every other block to zero. -/
def oneSlice (V : I → Type*) (i j : I) (A : Matrix (V i) (V j) ℂ) :
    Matrix (Σ i, V i) (Σ i, V i) ℂ :=
  unslice fun k l => if hk : i = k then if hl : j = l then by
    subst k
    subst l
    exact A
  else 0 else 0

@[simp]
theorem slice_oneSlice_self (V : I → Type*) (i j : I) (A : Matrix (V i) (V j) ℂ) :
    slice (oneSlice V i j A) i j = A := by
  simp [oneSlice]

theorem slice_oneSlice_ne (V : I → Type*) (i j : I) (A : Matrix (V i) (V j) ℂ)
    (k l : I) (h : i ≠ k ∨ j ≠ l) : slice (oneSlice V i j A) k l = 0 := by
  rcases h with h | h <;> simp [oneSlice, h]

/-- Pairing against a single block extracts the reversed block in the trace. -/
theorem trace_oneSlice (V : I → Type*) [Fintype I] [∀ i, Fintype (V i)]
    (i j : I) (A : Matrix (V i) (V j) ℂ)
    (B : Matrix (Σ i, V i) (Σ i, V i) ℂ) :
    (B * oneSlice V i j A).trace = (slice B j i * A).trace := by
  rw [trace_slices]
  calc
    (∑ k, (slice (B * oneSlice V i j A) k k).trace) =
        (slice (B * oneSlice V i j A) j j).trace := by
      apply Finset.sum_eq_single j
      · intro k _ hkj
        have hz : slice (B * oneSlice V i j A) k k = 0 := by
          rw [slice_mul]
          apply Finset.sum_eq_zero
          intro l _
          rw [slice_oneSlice_ne V i j A l k (Or.inr hkj.symm), Matrix.mul_zero]
        rw [hz, Matrix.trace_zero]
      · simp
    _ = (slice B j i * A).trace := by
      congr 1
      rw [slice_mul]
      calc
        (∑ k, slice B j k * slice (oneSlice V i j A) k j) =
            slice B j i * slice (oneSlice V i j A) i j := by
          apply Finset.sum_eq_single i
          · intro k _ hki
            rw [slice_oneSlice_ne V i j A k j (Or.inl hki.symm), Matrix.mul_zero]
          · simp
        _ = slice B j i * A := by rw [slice_oneSlice_self]

end Wormholes
