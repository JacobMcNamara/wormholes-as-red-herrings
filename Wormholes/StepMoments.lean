module

public import Wormholes.OperatorMoments
public import Wormholes.DiagramStep
public import Wormholes.DiagramMoments

/-!
# Positive moments from paired diagram operations

The form on tests is positive without any assumptions on the chosen
coordinates. Each coordinate is given by two mutually adjoint steps.
Exchanging their order on a single test is enough to construct a
commuting representation on the quotient by the radical.
-/

@[expose] public noncomputable section

open Matrix
open scoped Classical ComplexOrder

namespace Wormholes

variable {I J K : Type*} {E C : I → Type*}
  [∀ i, Fintype (E i)] [∀ i, Fintype (C i)] [Fintype K]

namespace MatrixDiagrams

variable {σ : Type*} (diagrams : MatrixDiagrams E C)

theorem moments_of_steps (A : σ → diagrams.Step K) (x : MatrixTest E C K)
    (g : Set (MvPolynomial σ ℝ))
    (hv : diagrams.pairing K (term x) (term x) = 1)
    (hc : ∀ i j, (A i).Interchanges (A j))
    (hz : ∀ q ∈ g, PolynomialTest (fun i => (A i).op) (term x) (diagrams.relations K) q 0) :
    ∃ L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ, L 1 = 1 ∧ (∀ p, 0 ≤ L (p * p)) ∧
      ∀ p, ∀ q ∈ g, L (p * q) = 0 := by
  refine moments_of_operators (diagrams.pairing K) (fun i => (A i).op) (term x)
    (diagrams.relations K) g diagrams.pairing_symmetric diagrams.pairing_nonneg hv ?_
    (fun i => (A i).symmetric)
    (fun i j => (A i).commute_pairing (A j) (hc i j)) hz
  intro a ha
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro b
  exact diagrams.relations_zero ha b

end MatrixDiagrams
end Wormholes
