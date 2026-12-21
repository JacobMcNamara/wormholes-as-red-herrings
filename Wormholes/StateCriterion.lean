module

public import Wormholes.TestPairing
public import Wormholes.DiagramCriterion

/-!
# It suffices to operate on the tested states, without a surjectivity hypothesis
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds}


open CategoryTheory Matrix
open scoped Kronecker
open scoped Classical

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
    (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)


variable (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws)

open MatrixDiagrams
variable {I K α : Type*} {E V : I → Type*}
  [∀ i, Fintype (E i)] [∀ i, Fintype (V i)] [Fintype K]

theorem coherentTensorators_of_states (diagrams : MatrixDiagrams E V) (j : α → MatrixTest E V K)
    (action : symmetricLaws.TensoratorEntryIndex sectors × Bool → Bool → α → α) (x : α)
    (hx : (diagrams.kernel (j x) (j x)).re = 1)
    (ha : ∀ i p q, diagrams.kernel (j (action i false p)) (j q) = diagrams.kernel (j p)
      (j (action i true q)))
    (hc : ∀ i k s t p, diagrams.Matches (j (action i s (action k t p)))
      (j (action k t (action i s p))))
    (hg : ∀ b c d, BothIn (LinearMap.ker (diagrams.statePairing j))
      (symmetricLaws.gramVec sectors (fun i => stateOp (action i)) (Finsupp.single x 1) b c d))
    (he : ∀ q : symmetricLaws.CoherenceEquation sectors unitorLaws twistLaws, BothIn (LinearMap.ker
      (diagrams.statePairing j))
      (symmetricLaws.coherenceVec sectors (fun i => stateOp (action i)) (Finsupp.single x 1) q.val)) :
    (symmetricLaws.coherentTensorators sectors unitorLaws twistLaws).Nonempty := by
  apply (symmetricLaws.coherentTensorators_iff_moments sectors unitorLaws twistLaws).mpr
  exact moments_of_operators (diagrams.statePairing j) (fun i => stateOp (action i)) (Finsupp.single x 1)
    (LinearMap.ker (diagrams.statePairing j)) _ (diagrams.statePairing_symmetric j)
      (diagrams.statePairing_nonneg j)
    ((diagrams.statePairing_single j x x).trans hx) le_rfl
    (fun i => diagrams.stateOp_symmetric j (action i) (ha i))
    (fun i k => diagrams.stateOp_interchange j (action i) (action k) (hc i k))
    (symmetricLaws.generator_test sectors _ _ _ unitorLaws twistLaws hg he)


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
