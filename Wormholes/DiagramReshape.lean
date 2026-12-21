module

public import Wormholes.PositiveProjection

/-!
# Transfer under trace-adjoint reshaping

A forward reshaping of diagram pairs commutes with transfer whenever its
adjoint for the bilinear trace pairing also preserves reverse diagram pairs.
The reshaping maps need not be assumed linear.
-/

@[expose] public noncomputable section

open Matrix

namespace Wormholes.MatrixDiagrams

variable {I J : Type*} {E C : I → Type*} {E' C' : J → Type*}
  [∀ i, Fintype (E i)] [∀ i, Fintype (C i)]
  [∀ k, Fintype (E' k)] [∀ k, Fintype (C' k)]

/-- Forward and reverse diagram-preserving maps that are adjoint for the
bilinear trace pairings commute with diagram transfer. -/
theorem transfer_reshape (diagrams : MatrixDiagrams E C) (diagrams' : MatrixDiagrams E' C')
    (i j : I) (k l : J)
    (fe : Matrix (E i) (E j) ℂ → Matrix (E' k) (E' l) ℂ)
    (fc : Matrix (C i) (C j) ℂ → Matrix (C' k) (C' l) ℂ)
    (re : Matrix (E' l) (E' k) ℂ → Matrix (E j) (E i) ℂ)
    (rc : Matrix (C' l) (C' k) ℂ → Matrix (C j) (C i) ℂ)
    (htrace_e : ∀ A B, (fe A * B).trace = (A * re B).trace)
    (htrace_c : ∀ A B, (fc A * B).trace = (A * rc B).trace)
    (hforward : ∀ a : MatrixPair E C i j, a ∈ diagrams.hom i j →
      (fe a.1, fc a.2) ∈ diagrams'.hom k l)
    (hreverse : ∀ b : MatrixPair E' C' l k, b ∈ diagrams'.hom l k →
      (re b.1, rc b.2) ∈ diagrams.hom j i)
    (M : Matrix (C i) (C j) ℂ) :
    diagrams'.transfer k l (fc M) = fe (diagrams.transfer i j M) := by
  change (diagrams'.project k l (fc M)).val.1 = fe (diagrams.project i j M).val.1
  refine congrArg Prod.fst (diagrams'.ext_trace _ _ (diagrams'.project k l (fc M)).property
    (hforward _ (diagrams.project i j M).property) ?_)
  intro d hd
  change ((diagrams'.project k l (fc M)).val.1 * d.1).trace =
    (fe (diagrams.project i j M).val.1 * d.1).trace
  calc
    ((diagrams'.project k l (fc M)).val.1 * d.1).trace = (fc M * d.2).trace :=
      diagrams'.project_trace k l (fc M) d hd
    _ = (M * rc d.2).trace := htrace_c M d.2
    _ = ((diagrams.project i j M).val.1 * re d.1).trace :=
      (diagrams.project_trace i j M _ (hreverse d hd)).symm
    _ = (fe (diagrams.project i j M).val.1 * d.1).trace :=
      (htrace_e _ d.1).symm

end Wormholes.MatrixDiagrams
