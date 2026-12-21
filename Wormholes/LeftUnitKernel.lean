module

public import Wormholes.KernelCoherence
public import Wormholes.LeftUnitFusion
public import Wormholes.UnitOccurrence

/-!
# The left-unit coherence equation in the intrinsic kernel
-/

@[expose] public noncomputable section

open CategoryTheory Matrix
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

attribute [local irreducible] MorphismDiagrams.eval

private theorem left_unit_fusion (unitorLaws : boundaryOps.UnitorLaws) (tri : boundaryOps.Triangles)
    (h : ∀ (i : sectors.Index) (hi : i ∈ symmetricLaws.sectorsInEquations sectors s),
      OrthonormalInsertions (insertions.basisAction unitorLaws i hi) (repHSProjector cylinders sectors i))
    (i m : sectors.Index) (hi : i ∈ symmetricLaws.sectorsInEquations sectors s)
      (hm : m ∈ symmetricLaws.sectorsInEquations sectors s)
    (hu : sectors.unitIndex spatial ∈ symmetricLaws.sectorsInEquations sectors s) (hmi : m = i)
    (f : sectors.rep m ⟶ symmetricLaws.prod (sectors.rep (sectors.unitIndex spatial)) (sectors.rep i))
    (z : FiberIndex cylinders sectors m) (a : FiberIndex cylinders sectors i) (p q : insertions.IndexAtBase) :
    insertions.overlap
      (((insertions.basisAction unitorLaws (sectors.unitIndex spatial) hu (unitBasis cylinders sectors
        spatial)).fusionPair
        (insertions.basisAction unitorLaws i hi a) (insertions.basisAction unitorLaws m hm z)
        (repHSProjector cylinders sectors (sectors.unitIndex spatial)) (repHSProjector cylinders sectors i)
          (insertions.hsProjector insertions.empty) f).forward p)
      q =
      (if z.val = a.val then
        sectors.scalar cylinders ((symmetricLaws.unitLSector sectors unitorLaws i).hom ≫
          imageDagger partitionFunction traceFolds f) else 0) *
        insertions.overlap p q := by
  subst m
  rw [insertions.basisAction_unit]
  simpa only [Fin.ext_iff] using
    symmetricLaws.fusionPair_unit_left sectors unitorLaws tri insertions.diagrams i (insertions.basisAction
      unitorLaws i hi) (h i hi)
      (insertions.hsProjector insertions.empty) f
      (sectors.scalar cylinders ((symmetricLaws.unitLSector sectors unitorLaws i).hom ≫
        imageDagger partitionFunction traceFolds f))
      (symmetricLaws.unitL_arrow_scalar sectors unitorLaws i f) z a insertions.resolution p q

/-- Complete orthonormal letter bases satisfy the source left-unit equation. -/
theorem kernelCoherence_left (unitorLaws : boundaryOps.UnitorLaws) (tri : boundaryOps.Triangles)
    (h : ∀ (i : sectors.Index) (hi : i ∈ symmetricLaws.sectorsInEquations sectors s),
      OrthonormalInsertions (insertions.basisAction unitorLaws i hi) (repHSProjector cylinders sectors i))
    (i : sectors.Index) (r : symmetricLaws.FusionBasisIndex sectors (sectors.unitIndex spatial) i)
    (z : FiberIndex cylinders sectors (symmetricLaws.outputSector sectors (sectors.unitIndex spatial) i r))
      (a : FiberIndex cylinders sectors i)
    (he : (symmetricLaws.unitLEquation sectors unitorLaws i r z a).sectorPairs ⊆ s)
      (p q : insertions.IndexAtBase) :
    insertions.kernelCoherence unitorLaws (symmetricLaws.unitLEquation sectors unitorLaws i r z a) p q := by
  have hb : (sectors.unitIndex spatial, i) ∈ s := he (by
    simp [SectorRepresentatives.MatrixEquation.sectorPairs, unitLEquation, entryIndex])
  have hf := insertions.left_unit_fusion unitorLaws tri h i (symmetricLaws.outputSector sectors
    (sectors.unitIndex spatial) i r)
    (symmetricLaws.sectorsInEquations_right sectors (sectors.unitIndex spatial, i) hb)
    (symmetricLaws.sectorsInEquations_output sectors (sectors.unitIndex spatial, i) hb r)
    (symmetricLaws.sectorsInEquations_left sectors (sectors.unitIndex spatial, i) hb)
    (symmetricLaws.unitL_label sectors unitorLaws i r) ((symmetricLaws.resolution sectors (sectors.unitIndex
      spatial) i).incl r) z a p q
  have hc : sectors.scalar cylinders ((symmetricLaws.unitLSector sectors unitorLaws i).hom ≫
      imageDagger partitionFunction traceFolds ((symmetricLaws.resolution sectors (sectors.unitIndex spatial)
        i).incl r)) =
      symmetricLaws.unitLMatrix sectors unitorLaws i r () := by
    simp only [unitLMatrix, SectorRepresentatives.SectorDecomposition.matrix, simpleDecomposition,
      Category.id_comp]
    rfl
  rw [hc] at hf
  change insertions.overlap ((insertions.entryAdjoints unitorLaws (symmetricLaws.entryIndex sectors
    (sectors.unitIndex spatial) i r z
    (unitBasis cylinders sectors spatial) a) hb).forward p) q = _ at hf
  simpa only [kernelCoherence, unitLEquation, Finsupp.support_single _
      (one_ne_zero : (1 : ℂ) ≠ 0), Finset.sum_singleton, Finsupp.single_eq_same,
    Finsupp.support_zero, Finset.sum_empty, add_zero, one_mul,
    insertions.pairAt_active unitorLaws (symmetricLaws.entryIndex sectors (sectors.unitIndex spatial) i r z
      (unitBasis cylinders sectors spatial) a) hb] using hf

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws.SectorInsertions
