module

public import Wormholes.DiagramProjection

/-!
# Bimodule and adjoint laws for diagram projection

The trace characterization of diagram projection makes it compatible with
multiplication by diagrams on either side and with conjugate transpose.
-/

@[expose] public noncomputable section

open Matrix

namespace Wormholes.MatrixDiagrams

variable {I : Type*} {E C : I → Type*}
  [∀ i, Fintype (E i)] [∀ i, Fintype (C i)]
  (diagrams : MatrixDiagrams E C) {i j k : I}

/-- Diagram projection commutes with multiplication by a diagram on the left. -/
theorem project_left (a : MatrixPair E C i j) (ha : a ∈ diagrams.hom i j)
    (M : Matrix (C j) (C k) ℂ) :
    (diagrams.project i k (a.2 * M)).val.1 = a.1 * (diagrams.project j k M).val.1 := by
  refine congrArg Prod.fst (diagrams.ext_trace _ _ (diagrams.project i k (a.2 * M)).property
    (diagrams.comp _ _ ha (diagrams.project j k M).property) ?_)
  intro d hd
  change ((diagrams.project i k (a.2 * M)).val.1 * d.1).trace =
    ((a.1 * (diagrams.project j k M).val.1) * d.1).trace
  rw [diagrams.project_trace i k (a.2 * M) d hd]
  calc
    ((a.2 * M) * d.2).trace = (M * (d.2 * a.2)).trace := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm a.2, Matrix.mul_assoc]
    _ = ((diagrams.project j k M).val.1 * (d.1 * a.1)).trace :=
      (diagrams.project_trace j k M _ (diagrams.comp d a hd ha)).symm
    _ = ((a.1 * (diagrams.project j k M).val.1) * d.1).trace := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm a.1, Matrix.mul_assoc]

/-- Diagram projection commutes with multiplication by a diagram on the right. -/
theorem project_right (M : Matrix (C i) (C j) ℂ)
    (a : MatrixPair E C j k) (ha : a ∈ diagrams.hom j k) :
    (diagrams.project i k (M * a.2)).val.1 = (diagrams.project i j M).val.1 * a.1 := by
  refine congrArg Prod.fst (diagrams.ext_trace _ _ (diagrams.project i k (M * a.2)).property
    (diagrams.comp _ _ (diagrams.project i j M).property ha) ?_)
  intro d hd
  change ((diagrams.project i k (M * a.2)).val.1 * d.1).trace =
    (((diagrams.project i j M).val.1 * a.1) * d.1).trace
  rw [diagrams.project_trace i k (M * a.2) d hd, Matrix.mul_assoc, Matrix.mul_assoc]
  exact (diagrams.project_trace i j M _ (diagrams.comp a d ha hd)).symm

/-- Diagram projection preserves conjugate transpose. -/
theorem project_adjoint (M : Matrix (C i) (C j) ℂ) :
    (diagrams.project j i Mᴴ).val.1 = (diagrams.project i j M).val.1ᴴ := by
  refine congrArg Prod.fst (diagrams.ext_trace _ _ (diagrams.project j i Mᴴ).property
    (diagrams.dagger _ (diagrams.project i j M).property) ?_)
  intro d hd
  change ((diagrams.project j i Mᴴ).val.1 * d.1).trace =
    ((diagrams.project i j M).val.1ᴴ * d.1).trace
  rw [diagrams.project_trace j i Mᴴ d hd]
  have h := congrArg star (diagrams.project_trace i j M _ (diagrams.dagger d hd))
  have ht : (d.1 * (diagrams.project i j M).val.1ᴴ).trace = (d.2 * Mᴴ).trace := by
    simpa only [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose] using h
  calc
    (Mᴴ * d.2).trace = (d.2 * Mᴴ).trace := Matrix.trace_mul_comm _ _
    _ = (d.1 * (diagrams.project i j M).val.1ᴴ).trace := ht.symm
    _ = ((diagrams.project i j M).val.1ᴴ * d.1).trace := Matrix.trace_mul_comm _ _

end Wormholes.MatrixDiagrams
