module

public import Wormholes.LinearMoments
public import Wormholes.DiagramRelations
public import Wormholes.OrderedMoments

/-!
# Diagram tests for the tensorator equations

Moving one coordinate across the diagram kernel gives a single
moment functional. Relations only have to be verified on the
generators. The proof gives positivity for every polynomial square.
-/

@[expose] public noncomputable section

open Matrix
open scoped Classical

namespace Wormholes.MatrixDiagrams

variable {I K σ : Type*} {E C : I → Type*}
  [∀ i, Fintype (E i)] [∀ i, Fintype (C i)] [Fintype K]
  (diagrams : MatrixDiagrams E C)

theorem pairing_identityIndex (i : I) (M : Matrix (C i) K ℂ) (v : E i → ℂ)
    (hm : M * Mᴴ = 1) (hv : star v ⬝ᵥ v = 1) :
    diagrams.pairing K (term ⟨i,M,v⟩) (term ⟨i,M,v⟩) = 1 := by
  have h : diagrams.transfer i i 1 = 1 := diagrams.transfer_pair i i (1,1) (diagrams.identity i)
  rw [pairing_term]
  simp only [kernel, hm, h, Matrix.one_mulVec, hv, Complex.one_re]

theorem moments_of_tests (T : MvPolynomial σ ℝ →ₗ[ℝ] Tests E C K)
    (g : Set (MvPolynomial σ ℝ))
    (hshift : CoordinateSymmetry (diagrams.pairing K) T)
    (h1 : diagrams.pairing K (T 1) (T 1) = 1) (hz : ∀ q ∈ g, T q ∈ diagrams.relations K) :
    ∃ L : MvPolynomial σ ℝ →ₗ[ℝ] ℝ, L 1 = 1 ∧ (∀ p, 0 ≤ L (p * p)) ∧
      ∀ p, ∀ q ∈ g, L (p * q) = 0 :=
  exists_positive_moment _ _ _ hshift h1 diagrams.pairing_nonneg
    (fun q hq y => diagrams.relations_zero (hz q hq) y)

end Wormholes.MatrixDiagrams

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} {A B C : Obj}


open CategoryTheory
open scoped Classical

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
    (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)


variable (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws)
  {I K : Type*} {E V : I → Type*}
  [∀ i, Fintype (E i)] [∀ i, Fintype (V i)] [Fintype K]
  (diagrams : MatrixDiagrams E V)
  (T : ComplexCoordinates.Poly (symmetricLaws.TensoratorEntryIndex sectors) →ₗ[ℝ] MatrixDiagrams.Tests E V K)
  (hshift : CoordinateSymmetry (diagrams.pairing K) T)
  (h1 : diagrams.pairing K (T 1) (T 1) = 1)

include hshift h1

theorem coherentTensorators_of_diagram_tests (hz : ∀ q ∈ symmetricLaws.generators sectors unitorLaws twistLaws,
    T q ∈ diagrams.relations K) :
    (symmetricLaws.coherentTensorators sectors unitorLaws twistLaws).Nonempty :=
  (symmetricLaws.coherentTensorators_iff_moments sectors unitorLaws twistLaws).mpr (diagrams.moments_of_tests
    T _ hshift h1 hz)

theorem coherentTensorators_of_ordered_tests (ord : LinearOrder sectors.Index) (tri : boundaryOps.Triangles)
    (hc : boundaryOps.CyclicLaw) (hr : boundaryOps.ReversalLaw)
    (hz : ∀ q ∈ symmetricLaws.orderedGenerators sectors unitorLaws twistLaws ord, T q ∈ diagrams.relations K) :
    (symmetricLaws.coherentTensorators sectors unitorLaws twistLaws).Nonempty := by
  obtain ⟨L,hL,hp,hm⟩ := diagrams.moments_of_tests T _ hshift h1 hz
  exact (symmetricLaws.coherentTensorators_iff_ordered_moments sectors unitorLaws twistLaws ord tri hc hr).mpr
    ⟨L,⟨hL,hp,fun q hq => hm q q (Or.inl hq)⟩,fun q hq => hm q q (Or.inr hq)⟩

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
