module

public import Wormholes.BasisExchange
public import Wormholes.SignedExchange
public import Wormholes.SingletonBasis
public import Wormholes.TensoratorIdentities

/-!
# Complete graded letter systems for any finite collection of sectors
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

variable (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws) (tri : boundaryOps.Triangles)
  (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
    (disjointUnion.obj A B))
  (hs : ∀ A B C, symmetricLaws.ketBoundaryIsos.DualityOnCylinderPairs A B C)
  (hp : symmetricLaws.AssocPentagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))
    (hh : symmetricLaws.SwapHexagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))

include unitorLaws twistLaws tri hi hs hp hh

/-- Each induction step uses a sign on just the new singleton factor. -/
theorem finite_graded (s : Finset sectors.Index) :
    ∃ insertions : symmetricLaws.SectorInsertions sectors s, insertions.GradedBasis twistLaws := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨_, SectorInsertions.graded_restrict _ (Finset.empty_subset _)
      (symmetricLaws.singleton_graded sectors unitorLaws twistLaws tri hi hs hp hh (sectors.unitIndex spatial))⟩
  | @insert i s _ ih =>
    obtain ⟨insertions,hA⟩ := ih
    let χ := symmetricLaws.singleton_rule sectors unitorLaws twistLaws tri hi hs hp hh i
    have hg := SectorInsertions.signed_graded _ insertions χ unitorLaws tri hi hs hp hh
      (symmetricLaws.singleton_graded sectors unitorLaws twistLaws tri hi hs hp hh i) hA
    have sub : insert i s ⊆ ({i} : Finset sectors.Index) ∪ s := by simp
    exact ⟨_, SectorInsertions.graded_restrict _ sub hg⟩

/-- The two inverse identities, both unit equations and every exchange of basis
insertions hold in the same system, including the special action at the unit. -/
theorem block_graded (s : Finset (sectors.Index × sectors.Index)) :
    ∃ insertions : symmetricLaws.SectorInsertions sectors (symmetricLaws.sectorsInEquations sectors s),
      insertions.GradedBasis twistLaws ∧ insertions.TensoratorIdentities unitorLaws ∧
      ∀ i (h : i ∈ symmetricLaws.sectorsInEquations sectors s) j (g : j ∈ symmetricLaws.sectorsInEquations
        sectors s)
        (c : FiberIndex cylinders sectors i) (d : FiberIndex cylinders sectors j),
        (insertions.basisAction unitorLaws i h c).Exchanges (repHSProjector cylinders sectors i)
          (insertions.basisAction unitorLaws j g d) (repHSProjector cylinders sectors j)
            (symmetricLaws.exchangeSign sectors twistLaws i j) := by
  obtain ⟨insertions,ha⟩ := symmetricLaws.finite_graded sectors unitorLaws twistLaws tri hi hs hp hh
    (symmetricLaws.sectorsInEquations sectors s)
  exact ⟨insertions, ha, insertions.tensoratorIdentities unitorLaws tri ha.orthonormal,
    insertions.basis_exchanges unitorLaws twistLaws tri hi hh ha⟩

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
