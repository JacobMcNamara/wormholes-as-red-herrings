module

public import Wormholes.GradedBasis
public import Wormholes.TensoratorEntryAdjoints
public import Wormholes.ExchangeUnit
public import Wormholes.ExchangePhase

/-!
# Exchange for basis actions with the canonical unit letter

Replacing the selected unit-sector letter by canonical unit insertion
preserves the exchange law. Non-unit pairs use the graded basis law;
unit pairs use the geometric triangle and hexagon.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws.SectorInsertions

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} {symmetricLaws : boundaryOps.SymmetricLaws} {sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds}
  {s : Finset (sectors.Index × sectors.Index)} (insertions : symmetricLaws.SectorInsertions sectors
    (symmetricLaws.sectorsInEquations sectors s))

open MorphismDiagrams

/-- The canonical basis actions satisfy the sector-graded exchange law. -/
theorem basis_exchanges (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws)
    (tri : boundaryOps.Triangles)
    (hi : ∀ a b, boundaryOps.comp (boundaryOps.swap b a) (boundaryOps.swap a b) = boundaryOps.ident
      (disjointUnion.obj a b))
    (hh : symmetricLaws.SwapHexagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))
      (h : insertions.GradedBasis twistLaws)
    (i : sectors.Index) (h_i : i ∈ symmetricLaws.sectorsInEquations sectors s)
    (j : sectors.Index) (h_j : j ∈ symmetricLaws.sectorsInEquations sectors s)
    (c : FiberIndex cylinders sectors i) (d : FiberIndex cylinders sectors j) :
    (insertions.basisAction unitorLaws i h_i c).Exchanges (repHSProjector cylinders sectors i)
      (insertions.basisAction unitorLaws j h_j d) (repHSProjector cylinders sectors j)
        (symmetricLaws.exchangeSign sectors twistLaws i j) := by
  by_cases hiu : i = sectors.unitIndex spatial
  · subst i
    rw [insertions.basisAction_unit]
    have hs : symmetricLaws.exchangeSign sectors twistLaws (sectors.unitIndex spatial) j = 1 := by
      unfold exchangeSign
      rw [symmetricLaws.sign_unit]
      norm_num
    rw [hs]
    exact symmetricLaws.unitInsertion_exchanges sectors unitorLaws insertions.diagrams (insertions.basisAction
      unitorLaws j h_j d)
      (repHSProjector cylinders sectors j) tri hh
  · by_cases hju : j = sectors.unitIndex spatial
    · subst j
      rw [insertions.basisAction_unit]
      have hs : symmetricLaws.exchangeSign sectors twistLaws i (sectors.unitIndex spatial) = 1 := by
        unfold exchangeSign
        rw [symmetricLaws.sign_unit]
        norm_num
      rw [hs]
      exact (symmetricLaws.unitInsertion sectors unitorLaws insertions.diagrams 1).exchanges_reverse
        (repHSProjector cylinders sectors (sectors.unitIndex spatial))
          (insertions.basisAction unitorLaws i h_i c)
        (repHSProjector cylinders sectors i) hi (by norm_num)
        (symmetricLaws.unitInsertion_exchanges sectors unitorLaws insertions.diagrams (insertions.basisAction
          unitorLaws i h_i c)
          (repHSProjector cylinders sectors i) tri hh)
    · rw [insertions.basisAction_nonunit unitorLaws i h_i c hiu, insertions.basisAction_nonunit unitorLaws
        j h_j d hju]
      exact h.exchanges i h_i j h_j c d

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws.SectorInsertions
