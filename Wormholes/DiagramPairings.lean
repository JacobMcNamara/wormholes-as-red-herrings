module

public import Wormholes.DiagramSlide
public import Wormholes.TransferCriteria

/-!
# The matrix identities for two evaluations

We compare two families of matrix entries using a map preserving the
Hilbert–Schmidt inner product. Taking adjoints gives the corresponding
identities for the opposite order.
-/

@[expose] public noncomputable section

open Matrix

namespace Wormholes.MatrixDiagrams

variable {I K : Type*} {E C : I → Type*}
  [∀ i, Fintype (E i)] [∀ i, Fintype (C i)] [Fintype K]
  (diagrams : MatrixDiagrams E C)

theorem slide_of_preservesPairing (x y u v : MatrixTest E C K)
    (r : Matrix (E x.label) (E y.label) ℂ → Matrix (E u.label) (E v.label) ℂ)
    (hf : ∀ p ∈ diagrams.hom x.label y.label, ∃ q ∈ diagrams.hom u.label v.label, q.1 = r p.1)
    (hb : ∀ q ∈ diagrams.hom u.label v.label, ∃ p ∈ diagrams.hom x.label y.label, q.1 = r p.1)
    (hi : ∀ M N, ((r M)ᴴ * r N).trace = (Mᴴ * N).trace)
    (hp : ∀ M, star x.vector ⬝ᵥ M.mulVec y.vector = star u.vector ⬝ᵥ (r M).mulVec v.vector)
    (ht : r (diagrams.transfer x.label y.label (x.matrix * y.matrixᴴ)) =
      diagrams.transfer u.label v.label (u.matrix * v.matrixᴴ)) :
    diagrams.Slide x y u v := by
  intro a ha
  obtain ⟨b, hbm, hba⟩ := hf a ha
  refine ⟨b, hbm, ?_, ?_⟩
  · rw [hba]
    exact hp _
  intro d hd
  obtain ⟨p, hpm, hdp⟩ := hb (d.1ᴴ, d.2ᴴ) (diagrams.dagger d hd)
  change d.1ᴴ = r p.1 at hdp
  have hpair (N : Matrix (E x.label) (E y.label) ℂ) :
      (r N * d.1).trace = (N * p.1ᴴ).trace := by
    have h := hi p.1 N
    rw [← hdp, Matrix.conjTranspose_conjTranspose] at h
    rw [Matrix.trace_mul_comm, h, Matrix.trace_mul_comm]
  refine ⟨(p.1ᴴ, p.2ᴴ), diagrams.dagger p hpm, ?_, ?_⟩
  · rw [hba]
    exact hpair _
  let M := x.matrix * y.matrixᴴ
  let N := u.matrix * v.matrixᴴ
  calc
    (M * p.2ᴴ).trace = (diagrams.transfer x.label y.label M * p.1ᴴ).trace :=
      (diagrams.project_trace _ _ M _ (diagrams.dagger p hpm)).symm
    _ = (r (diagrams.transfer x.label y.label M) * d.1).trace := (hpair _).symm
    _ = (diagrams.transfer u.label v.label N * d.1).trace := by rw [ht]
    _ = (N * d.2).trace := diagrams.project_trace _ _ N d hd

end Wormholes.MatrixDiagrams
