module

public import Wormholes.WordTracePairing

/-!
# Padding and partial trace on word endomorphisms

Padding is a unital star homomorphism. Its adjoint for the trace pairing
is a bimodule map that preserves the unnormalized trace and removes a
padded identity with a factor equal to the alphabet size.
-/

@[expose] public noncomputable section

open Matrix
open scoped Kronecker

namespace Wormholes

variable (d n : ℕ)
  (M A : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
  (N : Matrix (Fin (n+1) → Fin d) (Fin (n+1) → Fin d) ℂ)

theorem wordPad_mul : wordPad d n (M * A) = wordPad d n M * wordPad d n A := by
  let e := Fin.consEquiv (n := n) (fun _ => Fin d)
  apply Matrix.submatrix_injective e.surjective e.surjective
  dsimp only
  rw [← Matrix.submatrix_mul_equiv _ _ e e e, wordPad_kronecker, wordPad_kronecker,
    wordPad_kronecker, ← Matrix.mul_kronecker_mul, one_mul]

@[simp] theorem wordPad_one : wordPad d n 1 = 1 := by
  simpa only [permTail_one, gradedWord_one] using (gradedWord_tail 1 d n 1).symm

theorem wordPad_conjTranspose : wordPad d n Mᴴ = (wordPad d n M)ᴴ := by
  let e := Fin.consEquiv (n := n) (fun _ => Fin d)
  apply Matrix.submatrix_injective e.surjective e.surjective
  dsimp only
  rw [← Matrix.conjTranspose_submatrix, wordPad_kronecker, wordPad_kronecker,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

@[simp] theorem wordPartial_wordPad : wordPartial d n (wordPad d n M) = (d : ℂ) • M := by
  ext x y
  simp [Matrix.smul_apply]

theorem wordPartial_mul_left :
    wordPartial d n (wordPad d n M * N) = M * wordPartial d n N := by
  apply Matrix.ext_iff_trace_mul_left.mpr
  intro B
  rw [← wordPad_trace, ← Matrix.mul_assoc, ← wordPad_mul, wordPad_trace, Matrix.mul_assoc]

theorem wordPartial_mul_right :
    wordPartial d n (N * wordPad d n M) = wordPartial d n N * M := by
  apply Matrix.conjTranspose_injective
  rw [← wordPartial_conjTranspose, Matrix.conjTranspose_mul, ← wordPad_conjTranspose,
    wordPartial_mul_left, wordPartial_conjTranspose, Matrix.conjTranspose_mul]

theorem wordPartial_trace : (wordPartial d n N).trace = N.trace := by
  simpa only [wordPad_one, one_mul] using (wordPad_trace d n 1 N).symm

end Wormholes
