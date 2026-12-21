module

public import Wormholes.UnitSums
public import Wormholes.RepresentativeUnitors
public import Wormholes.PathExpansion
public import Wormholes.TensoratorAtUnit

/-!
# Outer unit paths

When a unit is the outer factor, expansion through the intermediate direct sum
collapses to the original channel followed by the corresponding natural
unit insertion.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws) (sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds)
  (tensorators : symmetricLaws.TensoratorMatrices sectors) (unitorLaws : boundaryOps.UnitorLaws)
    (twistLaws : boundaryOps.TwistLaws)
  (ht : tensorators ∈ symmetricLaws.linearSolutions sectors unitorLaws twistLaws)

include ht in
/-- A right-associated path with the unit at the far left is the two-input
channel followed by left insertion into its output. -/
theorem pathR_left (i j : sectors.Index) (a : FiberIndex cylinders sectors i)
    (b : FiberIndex cylinders sectors j)
    (m : sectors.Index) (z : FiberIndex cylinders sectors m) :
    symmetricLaws.pathR sectors tensorators (sectors.unitIndex spatial) i j (unitBasis cylinders sectors
      spatial) a b m z =
      symmetricLaws.tensoratorComponent sectors tensorators i j a b m z ≫ symmetricLaws.leftInsert sectors
        unitorLaws (symmetricLaws.pairHSProjector sectors i j) := by
  rw [symmetricLaws.pathR_expand]
  apply sum_unit_tensoratorComponents sectors cylinders (symmetricLaws.fusionDecomposition sectors i j) m z
    (symmetricLaws.leftInsert sectors unitorLaws (symmetricLaws.pairHSProjector sectors i j))
    (fun p r => (symmetricLaws.entryIndex sectors i j p r a b).eval tensorators)
    (fun p r => symmetricLaws.tensoratorComponent sectors tensorators (sectors.unitIndex spatial)
      ((symmetricLaws.fusionDecomposition sectors i j).sectorIndex p)
      (unitBasis cylinders sectors spatial) r m z ≫
        symmetricLaws.tensorMap (𝟙 (sectors.rep (sectors.unitIndex spatial)))
          ((symmetricLaws.fusionDecomposition sectors i j).incl p))
  intro p r
  rw [symmetricLaws.tensoratorComponent_unitL sectors tensorators unitorLaws twistLaws ht
    ((symmetricLaws.fusionDecomposition sectors i j).sectorIndex p) r m z]
  split_ifs with hm hz
  · rw [Category.assoc]
    congr 1
    simpa only [symmetricLaws.leftInsert_rep, tensorMap, pairObj] using
      (symmetricLaws.leftInsert_natural sectors unitorLaws (repHSProjector cylinders sectors
        ((symmetricLaws.fusionDecomposition sectors i j).sectorIndex p))
        (symmetricLaws.pairHSProjector sectors i j) ((symmetricLaws.fusionDecomposition sectors i j).incl
          p)).symm
  · exact Limits.zero_comp
  · exact Limits.zero_comp

include ht in
/-- A left-associated path with the unit at the far right is the two-input
channel followed by right insertion into its output. -/
theorem pathL_right (i j : sectors.Index) (a : FiberIndex cylinders sectors i)
    (b : FiberIndex cylinders sectors j)
    (m : sectors.Index) (z : FiberIndex cylinders sectors m) :
    symmetricLaws.pathL sectors tensorators i j (sectors.unitIndex spatial) a b (unitBasis cylinders sectors
      spatial) m z =
      symmetricLaws.tensoratorComponent sectors tensorators i j a b m z ≫ symmetricLaws.rightInsert sectors
        unitorLaws (symmetricLaws.pairHSProjector sectors i j) := by
  rw [symmetricLaws.pathL_expand]
  apply sum_unit_tensoratorComponents sectors cylinders (symmetricLaws.fusionDecomposition sectors i j) m z
    (symmetricLaws.rightInsert sectors unitorLaws (symmetricLaws.pairHSProjector sectors i j))
    (fun p r => (symmetricLaws.entryIndex sectors i j p r a b).eval tensorators)
    (fun p r => symmetricLaws.tensoratorComponent sectors tensorators ((symmetricLaws.fusionDecomposition
      sectors i j).sectorIndex p) (sectors.unitIndex spatial)
      r (unitBasis cylinders sectors spatial) m z ≫
        symmetricLaws.tensorMap ((symmetricLaws.fusionDecomposition sectors i j).incl p)
          (𝟙 (sectors.rep (sectors.unitIndex spatial))))
  intro p r
  rw [symmetricLaws.tensoratorComponent_unitR sectors tensorators unitorLaws twistLaws ht
    ((symmetricLaws.fusionDecomposition sectors i j).sectorIndex p) r m z]
  split_ifs with hm hz
  · rw [Category.assoc]
    congr 1
    simpa only [symmetricLaws.rightInsert_rep, tensorMap, pairObj] using
      (symmetricLaws.rightInsert_natural sectors unitorLaws (repHSProjector cylinders sectors
        ((symmetricLaws.fusionDecomposition sectors i j).sectorIndex p))
        (symmetricLaws.pairHSProjector sectors i j) ((symmetricLaws.fusionDecomposition sectors i j).incl
          p)).symm
  · exact Limits.zero_comp
  · exact Limits.zero_comp

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
