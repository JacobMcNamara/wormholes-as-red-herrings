module

public import Wormholes.DiagramKernel
public import Wormholes.DiagramBimodule

/-!
# Balanced matrix tests

The positive diagram kernel respects addition of amplitudes and probes.
An amplitude scalar moves to the probe by complex conjugation, and a
diagram moves from the amplitude to the probe by conjugate transpose.
-/

@[expose] public noncomputable section

open Matrix

namespace Wormholes.MatrixDiagrams

variable {I K : Type*} {E C : I → Type*}
  [∀ i, Fintype (E i)] [∀ i, Fintype (C i)] [Fintype K]
  (diagrams : MatrixDiagrams E C) {i j : I}

/-- A diagram acting on an amplitude moves to the probe as its adjoint. -/
theorem kernel_move (a : MatrixPair E C i j) (ha : a ∈ diagrams.hom i j)
    (M : Matrix (C j) K ℂ) (v : E i → ℂ) (y : MatrixTest E C K) :
    diagrams.kernel ⟨i, a.2 * M, v⟩ y = diagrams.kernel ⟨j, M, a.1ᴴ.mulVec v⟩ y := by
  change star v ⬝ᵥ ((diagrams.project i y.label ((a.2 * M) * y.matrixᴴ)).val.1 *ᵥ
      y.vector) =
    star (a.1ᴴ *ᵥ v) ⬝ᵥ ((diagrams.project j y.label (M * y.matrixᴴ)).val.1 *ᵥ
      y.vector)
  rw [Matrix.mul_assoc, diagrams.project_left a ha, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]

/-- The first amplitude enters the kernel additively. -/
theorem kernel_add_matrix (M N : Matrix (C i) K ℂ) (v : E i → ℂ)
    (y : MatrixTest E C K) :
    diagrams.kernel ⟨i, M + N, v⟩ y = diagrams.kernel ⟨i, M, v⟩ y + diagrams.kernel ⟨i, N, v⟩ y := by
  simp [kernel, Matrix.add_mul, Matrix.add_mulVec]

/-- The first probe enters the kernel additively. -/
theorem kernel_add_vector (M : Matrix (C i) K ℂ) (v w : E i → ℂ)
    (y : MatrixTest E C K) :
    diagrams.kernel ⟨i, M, v + w⟩ y = diagrams.kernel ⟨i, M, v⟩ y + diagrams.kernel ⟨i, M, w⟩ y := by
  simp [kernel]

/-- An amplitude scalar moves to the probe after complex conjugation. -/
theorem kernel_balance (z : ℂ) (M : Matrix (C i) K ℂ) (v : E i → ℂ)
    (y : MatrixTest E C K) :
    diagrams.kernel ⟨i, z • M, v⟩ y = diagrams.kernel ⟨i, M, star z • v⟩ y := by
  simp [kernel, Matrix.smul_mul, Matrix.smul_mulVec]

end Wormholes.MatrixDiagrams
