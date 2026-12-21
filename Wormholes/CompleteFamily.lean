module

public import Wormholes.SectorInsertionBases
public import Wormholes.TensoratorColumnIdentity
public import Wormholes.KernelInterchange
public import Wormholes.KernelInverse

/-!
# The Gram identity for arbitrarily many tensorator blocks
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

theorem gram_of_orthonormal (unitorLaws : boundaryOps.UnitorLaws) (ha : insertions.HasOrthonormalInsertions)
    (b : sectors.Index × sectors.Index)
    (hb : b ∈ s) (c d : sectors.InputIndex cylinders b.1 b.2) (p q : insertions.IndexAtBase) :
    insertions.kernelGram unitorLaws b c d p q :=
  insertions.kernelGram_of_orthonormal unitorLaws (insertions.basisAction_orthonormal unitorLaws ha) b hb c d p q

theorem mixed_of_rows (unitorLaws : boundaryOps.UnitorLaws) (ha : insertions.HasOrthonormalInsertions)
    (hr : ∀ b ∈ s, ∀ r t p q, insertions.kernelRows unitorLaws b r t p q)
    (hf : insertions.ForwardCommutes unitorLaws) : insertions.MixedCommutes unitorLaws :=
  insertions.commute_backward unitorLaws (insertions.gram_of_orthonormal unitorLaws ha) hr hf

end SectorInsertions

variable (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws) (tri : boundaryOps.Triangles)
  (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
    (disjointUnion.obj A B))
  (hs : ∀ A B C, symmetricLaws.ketBoundaryIsos.DualityOnCylinderPairs A B C)
  (hp : symmetricLaws.AssocPentagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))
    (hh : symmetricLaws.SwapHexagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))

include unitorLaws twistLaws tri hi hs hp hh in
/-- A single family realizes the column identities of every selected
block simultaneously, including all pairs of distinct columns. -/
theorem orthonormal_for_sectorPairs (s : Finset (sectors.Index × sectors.Index)) :
    ∃ insertions : symmetricLaws.SectorInsertions sectors (symmetricLaws.sectorsInEquations sectors s),
      insertions.HasOrthonormalInsertions ∧
      ∀ b ∈ s, ∀ c d p q, insertions.kernelGram unitorLaws b c d p q := by
  obtain ⟨insertions,h⟩ := symmetricLaws.finite_orthonormalInsertions sectors unitorLaws twistLaws tri hi
    hs hp hh (symmetricLaws.sectorsInEquations sectors s)
  exact ⟨insertions,h,insertions.gram_of_orthonormal unitorLaws h⟩

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
