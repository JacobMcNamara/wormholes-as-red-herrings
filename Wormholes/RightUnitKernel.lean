module

public import Wormholes.KernelCoherence
public import Wormholes.RightUnitFusion
public import Wormholes.UnitOccurrence

/-!
# The right-unit equation for letter kernels
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws.SectorInsertions

open MorphismDiagrams

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} {symmetricLaws : boundaryOps.SymmetricLaws} {sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds}
  {s : Finset (sectors.Index × sectors.Index)} (insertions : symmetricLaws.SectorInsertions sectors
    (symmetricLaws.sectorsInEquations sectors s))

attribute [local irreducible] MorphismDiagrams.eval

private theorem right_unit_fusion (unitorLaws : boundaryOps.UnitorLaws) (tri : boundaryOps.Triangles)
    (i m : sectors.Index) (hi : i ∈ symmetricLaws.sectorsInEquations sectors s)
      (hm : m ∈ symmetricLaws.sectorsInEquations sectors s)
    (hu : sectors.unitIndex spatial ∈ symmetricLaws.sectorsInEquations sectors s) (hmi : m = i)
    (h : OrthonormalInsertions (insertions.basisAction unitorLaws i hi) (repHSProjector cylinders sectors i))
    (f : sectors.rep m ⟶ symmetricLaws.prod (sectors.rep i) (sectors.rep (sectors.unitIndex spatial)))
    (z : FiberIndex cylinders sectors m) (a : FiberIndex cylinders sectors i) (p q : insertions.IndexAtBase) :
    insertions.overlap
      (((insertions.basisAction unitorLaws i hi a).fusionPair
        (insertions.basisAction unitorLaws (sectors.unitIndex spatial) hu (unitBasis cylinders sectors
          spatial)) (insertions.basisAction unitorLaws m hm z)
        (repHSProjector cylinders sectors i) (repHSProjector cylinders sectors (sectors.unitIndex spatial))
          (insertions.hsProjector insertions.empty) f).forward p)
      q =
      (if z.val = a.val then
        sectors.scalar cylinders ((symmetricLaws.unitRSector sectors unitorLaws i).hom ≫
          imageDagger partitionFunction traceFolds f) else 0) *
        insertions.overlap p q := by
  subst m
  rw [insertions.basisAction_unit]
  simpa only [Fin.ext_iff] using
    symmetricLaws.fusionPair_unit_right sectors unitorLaws tri insertions.diagrams i (insertions.basisAction
      unitorLaws i hi) h
      (insertions.hsProjector insertions.empty) f z a insertions.resolution p q

/-- The right-unit entry agrees with the scalar of the right insertion in
the chosen resolution, on every pair of sample states. -/
theorem kernelCoherence_right (unitorLaws : boundaryOps.UnitorLaws) (tri : boundaryOps.Triangles)
    (h : ∀ (i : sectors.Index) (hi : i ∈ symmetricLaws.sectorsInEquations sectors s),
      OrthonormalInsertions (insertions.basisAction unitorLaws i hi) (repHSProjector cylinders sectors i))
    (i : sectors.Index) (r : symmetricLaws.FusionBasisIndex sectors i (sectors.unitIndex spatial))
    (z : FiberIndex cylinders sectors (symmetricLaws.outputSector sectors i (sectors.unitIndex spatial) r))
      (a : FiberIndex cylinders sectors i)
    (he : (symmetricLaws.unitREquation sectors unitorLaws i r z a).sectorPairs ⊆ s)
      (p q : insertions.IndexAtBase) :
    insertions.kernelCoherence unitorLaws (symmetricLaws.unitREquation sectors unitorLaws i r z a) p q := by
  let e := symmetricLaws.entryIndex sectors i (sectors.unitIndex spatial) r z a (unitBasis cylinders sectors
    spatial)
  have hb : (i, sectors.unitIndex spatial) ∈ s := he (by
    simp [SectorRepresentatives.MatrixEquation.sectorPairs, unitREquation, entryIndex])
  have hc : symmetricLaws.unitRMatrix sectors unitorLaws i r () = sectors.scalar cylinders
    ((symmetricLaws.unitRSector sectors unitorLaws i).hom ≫
      imageDagger partitionFunction traceFolds ((symmetricLaws.resolution sectors i (sectors.unitIndex
        spatial)).incl r)) := by
    simp only [unitRMatrix, SectorRepresentatives.SectorDecomposition.matrix, simpleDecomposition,
      Category.id_comp]
    rfl
  simp only [kernelCoherence, unitREquation, Finsupp.support_single _
      (one_ne_zero : (1 : ℂ) ≠ 0), Finset.sum_singleton, Finsupp.single_eq_same,
    Finsupp.support_zero, Finset.sum_empty, add_zero, one_mul]
  rw [insertions.pairAt_active unitorLaws e hb, hc]
  exact insertions.right_unit_fusion unitorLaws tri i (symmetricLaws.outputSector sectors i
    (sectors.unitIndex spatial) r)
    (symmetricLaws.sectorsInEquations_left sectors (i, sectors.unitIndex spatial) hb)
    (symmetricLaws.sectorsInEquations_output sectors (i, sectors.unitIndex spatial) hb r)
    (symmetricLaws.sectorsInEquations_right sectors (i, sectors.unitIndex spatial) hb)
    (symmetricLaws.unitR_label sectors unitorLaws i r) (h i _) ((symmetricLaws.resolution sectors i
      (sectors.unitIndex spatial)).incl r) z a p q

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws.SectorInsertions
