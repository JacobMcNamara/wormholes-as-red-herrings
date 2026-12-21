module

public import Wormholes.DiagramKernel

/-!
# Pairing criteria for diagram transfer

Transfer is characterized by its membership in the first diagram evaluation
and by trace pairings against adjoints of diagrams in the same hom space.
Consequently it depends only on that hom subspace.
-/

@[expose] public noncomputable section
open Matrix

namespace Wormholes.MatrixDiagrams

variable {I : Type*} {E C : I → Type*}
  [∀ i, Fintype (E i)] [∀ i, Fintype (C i)]
  (diagrams : MatrixDiagrams E C)

/-- Transfer has the prescribed Hermitian trace pairings against diagrams. -/
theorem transfer_pairing (i j : I) (x : Matrix (C i) (C j) ℂ)
    (p : MatrixPair E C i j) (hp : p ∈ diagrams.hom i j) :
    (p.1ᴴ * diagrams.transfer i j x).trace = (p.2ᴴ * x).trace := by
  change (p.1ᴴ * (diagrams.project i j x).val.1).trace = (p.2ᴴ * x).trace
  calc
    (p.1ᴴ * (diagrams.project i j x).val.1).trace = ((diagrams.project i j x).val.1 * p.1ᴴ).trace :=
      Matrix.trace_mul_comm _ _
    _ = (x * p.2ᴴ).trace := diagrams.project_trace i j x _ (diagrams.dagger p hp)
    _ = (p.2ᴴ * x).trace := Matrix.trace_mul_comm _ _

/-- A represented matrix with the defining trace pairings is the transfer. -/
theorem transfer_unique_pairing (i j : I) (x : Matrix (C i) (C j) ℂ)
    (y : Matrix (E i) (E j) ℂ)
    (hy : ∃ z, (y,z) ∈ diagrams.hom i j)
    (hp : ∀ p ∈ diagrams.hom i j, (p.1ᴴ * y).trace = (p.2ᴴ * x).trace) :
    diagrams.transfer i j x = y := by
  obtain ⟨z,hz⟩ := hy
  have he : (diagrams.project i j x).val = (y,z) := by
    apply diagrams.ext_trace _ _ (diagrams.project i j x).property hz
    intro d hd
    have ht := hp (d.1ᴴ,d.2ᴴ) (diagrams.dagger d hd)
    simp only [Matrix.conjTranspose_conjTranspose] at ht
    calc
      ((diagrams.project i j x).val.1 * d.1).trace = (x * d.2).trace :=
        diagrams.project_trace i j x d hd
      _ = (d.2 * x).trace := Matrix.trace_mul_comm _ _
      _ = (d.1 * y).trace := ht.symm
      _ = (y * d.1).trace := Matrix.trace_mul_comm _ _
  exact congrArg Prod.fst he

/-- Equal hom subspaces determine the same transfer, independently of all
other diagram spaces. -/
theorem transfer_eq_of_hom (i j : I) (diagrams' : MatrixDiagrams E C)
    (e : diagrams.hom i j = diagrams'.hom i j) (x : Matrix (C i) (C j) ℂ) :
    diagrams.transfer i j x = diagrams'.transfer i j x := by
  apply diagrams.transfer_unique_pairing i j x (diagrams'.transfer i j x)
  · refine ⟨(diagrams'.project i j x).val.2, ?_⟩
    rw [e]
    exact (diagrams'.project i j x).property
  · intro p hp
    exact diagrams'.transfer_pairing i j x p (e ▸ hp)

end Wormholes.MatrixDiagrams
