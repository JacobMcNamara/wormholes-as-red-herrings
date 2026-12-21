module

public import Wormholes.MatrixDiagrams

/-!
# Trace projection onto rectangular diagram spaces

Pairing a diagram with reverse diagrams identifies its space with their
linear dual. Under this identification, the traces of an arbitrary matrix
against the second evaluation determine a unique diagram.
-/

@[expose] public noncomputable section

open Matrix

namespace Wormholes.MatrixDiagrams

variable {I : Type*} {E C : I → Type*}
  [∀ i, Fintype (E i)] [∀ i, Fintype (C i)]
  (diagrams : MatrixDiagrams E C) (i j : I)

/-- The trace pairing on the first evaluation. -/
def traceDual : ↥(diagrams.hom i j) →ₗ[ℂ] Module.Dual ℂ ↥(diagrams.hom j i) where
  toFun a :=
    { toFun d := (a.val.1 * d.val.1).trace
      map_add' d e := by simp [Matrix.mul_add]
      map_smul' c d := by simp }
  map_add' a b := by ext d; simp [Matrix.add_mul]
  map_smul' c a := by ext d; simp

theorem traceDual_injective : Function.Injective (diagrams.traceDual i j) := by
  intro a b h
  apply Subtype.ext
  apply diagrams.ext_trace _ _ a.property b.property
  intro d hd
  exact DFunLike.congr_fun h ⟨d, hd⟩

theorem finrank_hom_le : Module.finrank ℂ ↥(diagrams.hom i j) ≤ Module.finrank ℂ ↥(diagrams.hom j i) := by
  have h := LinearMap.finrank_le_finrank_of_injective (diagrams.traceDual_injective i j)
  rwa [Subspace.dual_finrank_eq] at h

/-- Separation in both directions makes the trace pairing perfect. -/
def traceEquiv : ↥(diagrams.hom i j) ≃ₗ[ℂ] Module.Dual ℂ ↥(diagrams.hom j i) := by
  have hdim : Module.finrank ℂ ↥(diagrams.hom i j) =
      Module.finrank ℂ (Module.Dual ℂ ↥(diagrams.hom j i)) := by
    rw [Subspace.dual_finrank_eq]
    exact le_antisymm (diagrams.finrank_hom_le i j) (diagrams.finrank_hom_le j i)
  exact LinearEquiv.ofBijective (diagrams.traceDual i j) ⟨diagrams.traceDual_injective i j,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp
      (diagrams.traceDual_injective i j)⟩

/-- Testing a matrix against the second evaluation of reverse diagrams. -/
def matrixDual : Matrix (C i) (C j) ℂ →ₗ[ℂ] Module.Dual ℂ ↥(diagrams.hom j i) where
  toFun M :=
    { toFun d := (M * d.val.2).trace
      map_add' d e := by simp [Matrix.mul_add]
      map_smul' c d := by simp }
  map_add' M N := by ext d; simp [Matrix.add_mul]
  map_smul' c M := by ext d; simp

/-- Project a matrix in the second evaluation onto the paired diagram space. -/
def project : Matrix (C i) (C j) ℂ →ₗ[ℂ] ↥(diagrams.hom i j) :=
  (diagrams.traceEquiv i j).symm.toLinearMap.comp (diagrams.matrixDual i j)

theorem project_trace (M : Matrix (C i) (C j) ℂ) (d : MatrixPair E C j i)
    (hd : d ∈ diagrams.hom j i) : ((diagrams.project i j M).val.1 * d.1).trace = (M * d.2).trace :=
  DFunLike.congr_fun ((diagrams.traceEquiv i j).apply_symm_apply (diagrams.matrixDual i j M)) ⟨d, hd⟩

/-- On a diagram's second coordinate, the projection recovers the original pair. -/
theorem project_pair (d : MatrixPair E C i j) (hd : d ∈ diagrams.hom i j) :
    (diagrams.project i j d.2).val = d := by
  apply diagrams.ext_trace _ _ (diagrams.project i j d.2).property hd
  intro b hb
  rw [diagrams.project_trace i j d.2 b hb]
  exact (diagrams.trace_eq _ (diagrams.comp _ _ hd hb)).symm

end Wormholes.MatrixDiagrams
