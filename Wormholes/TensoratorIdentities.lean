module

public import Wormholes.CompleteFamily
public import Wormholes.TensoratorRowIdentity
public import Wormholes.LeftUnitKernel
public import Wormholes.RightUnitKernel

/-!
# Unitarity and the two unit equations for (9.11)

The orthonormal insertions for a finite set of sectors give the column
and row identities and compatibility with both unitors. The remaining
conditions in `ForwardTests` are commutativity of the operators for
matrix entries, symmetry and associativity. These are identities to
be proved in the pairing used to construct the tensorators.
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


open MorphismDiagrams
namespace SectorInsertions
variable {symmetricLaws sectors} {s : Finset (sectors.Index × sectors.Index)}
  (insertions : symmetricLaws.SectorInsertions sectors (symmetricLaws.sectorsInEquations sectors s))

variable (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws)

/-- The two Gram identities and the two unit equations for φ^𝒵
tested in the pairing. -/
structure TensoratorIdentities : Prop where
  columns : ∀ b ∈ s, ∀ c d p q, insertions.kernelGram unitorLaws b c d p q
  rows : ∀ b ∈ s, ∀ r r' p q, insertions.kernelRows unitorLaws b r r' p q
  left : ∀ i r z a, (symmetricLaws.unitLEquation sectors unitorLaws i r z a).sectorPairs ⊆ s →
    ∀ p q, insertions.kernelCoherence unitorLaws (symmetricLaws.unitLEquation sectors unitorLaws i r z a) p q
  right : ∀ i r z a, (symmetricLaws.unitREquation sectors unitorLaws i r z a).sectorPairs ⊆ s →
    ∀ p q, insertions.kernelCoherence unitorLaws (symmetricLaws.unitREquation sectors unitorLaws i r z a) p q

theorem tensoratorIdentities (tri : boundaryOps.Triangles) (ha : insertions.HasOrthonormalInsertions) :
    insertions.TensoratorIdentities unitorLaws where
  columns := insertions.gram_of_orthonormal unitorLaws ha
  rows := insertions.kernelRows_of_orthonormal unitorLaws (insertions.basisAction_orthonormal unitorLaws ha)
  left := insertions.kernelCoherence_left unitorLaws tri (insertions.basisAction_orthonormal unitorLaws ha)
  right := insertions.kernelCoherence_right unitorLaws tri (insertions.basisAction_orthonormal unitorLaws ha)

/-- For the remaining three identities it suffices to test the
entry operators without their adjoints. -/
structure ForwardTests : Prop where
  commute : insertions.ForwardCommutes unitorLaws
  exchange : ∀ i j r z a b, (symmetricLaws.swapEquation sectors twistLaws i j r z a b).sectorPairs ⊆ s →
    ∀ p q, insertions.kernelCoherence unitorLaws (symmetricLaws.swapEquation sectors twistLaws i j r z a b) p q
  assoc : ∀ i j k r z a b c, (symmetricLaws.assocEquation sectors i j k r z a b c).sectorPairs ⊆ s →
    ∀ p q, insertions.kernelCoherence unitorLaws (symmetricLaws.assocEquation sectors i j k r z a b c) p q

theorem checks_of_forward (h : insertions.TensoratorIdentities unitorLaws)
    (hf : insertions.ForwardTests unitorLaws twistLaws) :
    insertions.Checks unitorLaws twistLaws := by
  apply insertions.checks_of_kernel unitorLaws twistLaws hf.commute
    (insertions.commute_backward unitorLaws h.columns h.rows hf.commute) h.columns
  rintro ⟨E,hE⟩
  cases hE with
  | left i r z a => exact h.left i r z a
  | right i r z a => exact h.right i r z a
  | exchange i j r z a b => exact hf.exchange i j r z a b
  | assoc i j k r z a b c => exact hf.assoc i j k r z a b c

end SectorInsertions

variable (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws) (tri : boundaryOps.Triangles)
  (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
    (disjointUnion.obj A B))
  (hs : ∀ A B C, symmetricLaws.ketBoundaryIsos.DualityOnCylinderPairs A B C)
  (hp : symmetricLaws.AssocPentagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))
    (hh : symmetricLaws.SwapHexagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))

include unitorLaws twistLaws tri hi hs hp hh in
theorem block_identities (s : Finset (sectors.Index × sectors.Index)) :
    ∃ insertions : symmetricLaws.SectorInsertions sectors (symmetricLaws.sectorsInEquations sectors s),
      insertions.HasOrthonormalInsertions ∧ insertions.TensoratorIdentities unitorLaws := by
  obtain ⟨insertions,h⟩ := symmetricLaws.finite_orthonormalInsertions sectors unitorLaws twistLaws tri hi
    hs hp hh (symmetricLaws.sectorsInEquations sectors s)
  exact ⟨insertions,h,insertions.tensoratorIdentities unitorLaws tri h⟩

include tri in
theorem coherentTensorators_of_forward_tests
    (h : ∀ s : Finset (sectors.Index × sectors.Index), ∃ insertions : symmetricLaws.SectorInsertions sectors
      (symmetricLaws.sectorsInEquations sectors s),
      insertions.HasOrthonormalInsertions ∧ insertions.ForwardTests unitorLaws twistLaws) :
    (symmetricLaws.coherentTensorators sectors unitorLaws twistLaws).Nonempty := by
  apply symmetricLaws.coherentTensorators_of_fusion_checks sectors unitorLaws twistLaws
  intro s
  obtain ⟨insertions,ha,hf⟩ := h s
  exact ⟨insertions,insertions.checks_of_forward unitorLaws twistLaws (insertions.tensoratorIdentities
    unitorLaws tri ha) hf⟩

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
