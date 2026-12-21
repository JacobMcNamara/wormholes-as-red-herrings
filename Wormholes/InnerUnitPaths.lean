module

public import Wormholes.PathExpansion
public import Wormholes.UnitSums
public import Wormholes.LinearSolutions

/-!
# Removing the unit from the first pair that is tensored

The linear equations express each column of the inner tensorator as a
unitor. Composition with an arbitrary outer channel is linear in the
inclusion, so the sum over all intermediate coordinates collapses.
-/

@[expose] public noncomputable section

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

variable (tensorators : symmetricLaws.TensoratorMatrices sectors)

def extendL (X : ProjectorImage bordisms partitionFunction traceFolds) (i j : sectors.Index)
    (a : FiberIndex cylinders sectors i) (b : FiberIndex cylinders sectors j) (m : sectors.Index)
      (z : FiberIndex cylinders sectors m) :
    (sectors.rep i ⟶ X) →ₗ[ℂ] (sectors.rep m ⟶ symmetricLaws.prod X (sectors.rep j)) :=
  (Linear.leftComp ℂ (symmetricLaws.prod X (sectors.rep j)) (symmetricLaws.tensoratorComponent sectors
    tensorators i j a b m z)).comp
    ((symmetricLaws.ketBoundaryIsos.partialComposition.tensorHomLinear partitionFunction traceFolds cylinders
      symmetricLaws.coherent.gluing
      (X := sectors.rep i) (Y := X) (A := sectors.rep j) (B := sectors.rep j)).flip (𝟙 (sectors.rep j)))

def extendR (X : ProjectorImage bordisms partitionFunction traceFolds) (i j : sectors.Index)
    (a : FiberIndex cylinders sectors i) (b : FiberIndex cylinders sectors j) (m : sectors.Index)
      (z : FiberIndex cylinders sectors m) :
    (sectors.rep j ⟶ X) →ₗ[ℂ] (sectors.rep m ⟶ symmetricLaws.prod (sectors.rep i) X) :=
  (Linear.leftComp ℂ (symmetricLaws.prod (sectors.rep i) X) (symmetricLaws.tensoratorComponent sectors
    tensorators i j a b m z)).comp
    (symmetricLaws.ketBoundaryIsos.partialComposition.tensorHomLinear partitionFunction traceFolds cylinders
      symmetricLaws.coherent.gluing
      (X := sectors.rep i) (Y := sectors.rep i) (A := sectors.rep j) (B := X) (𝟙 (sectors.rep i)))

variable (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws)
  (ht : tensorators ∈ symmetricLaws.linearSolutions sectors unitorLaws twistLaws)
include ht

theorem pathL_left (i j : sectors.Index)
    (a : FiberIndex cylinders sectors i) (b : FiberIndex cylinders sectors j) (m : sectors.Index)
      (z : FiberIndex cylinders sectors m) :
    symmetricLaws.pathL sectors tensorators (sectors.unitIndex spatial) i j (unitBasis cylinders sectors
      spatial) a b m z =
      symmetricLaws.tensoratorComponent sectors tensorators i j a b m z ≫ symmetricLaws.tensorMap
        (symmetricLaws.unitLSector sectors unitorLaws i).hom (𝟙 (sectors.rep j)) := by
  rw [symmetricLaws.pathL_expand]
  refine sum_unit_entries sectors cylinders (symmetricLaws.fusionDecomposition sectors (sectors.unitIndex
    spatial) i)
    i (symmetricLaws.unitL_label sectors unitorLaws i) a (symmetricLaws.unitLSector sectors unitorLaws i).hom
    (fun k r => symmetricLaws.extendL sectors tensorators (symmetricLaws.pairObj sectors (sectors.unitIndex
      spatial) i) k j r b m z)
    (fun p r => (symmetricLaws.entryIndex sectors (sectors.unitIndex spatial) i p r (unitBasis cylinders
      sectors spatial) a).eval tensorators) ?_
  intro p r
  have he := (symmetricLaws.unitLEquation_iff sectors unitorLaws i p r a tensorators).mp (ht.1 _ _ _ _)
  refine he.trans ?_
  simp only [unitLMatrix, SectorRepresentatives.SectorDecomposition.matrix, simpleDecomposition,
    Category.id_comp]

theorem pathL_middle (i j : sectors.Index)
    (a : FiberIndex cylinders sectors i) (b : FiberIndex cylinders sectors j) (m : sectors.Index)
      (z : FiberIndex cylinders sectors m) :
    symmetricLaws.pathL sectors tensorators i (sectors.unitIndex spatial) j a (unitBasis cylinders sectors
      spatial) b m z =
      symmetricLaws.tensoratorComponent sectors tensorators i j a b m z ≫ symmetricLaws.tensorMap
        (symmetricLaws.unitRSector sectors unitorLaws i).hom (𝟙 (sectors.rep j)) := by
  rw [symmetricLaws.pathL_expand]
  refine sum_unit_entries sectors cylinders (symmetricLaws.fusionDecomposition sectors i (sectors.unitIndex
    spatial))
    i (symmetricLaws.unitR_label sectors unitorLaws i) a (symmetricLaws.unitRSector sectors unitorLaws i).hom
    (fun k r => symmetricLaws.extendL sectors tensorators (symmetricLaws.pairObj sectors i (sectors.unitIndex
      spatial)) k j r b m z)
    (fun p r => (symmetricLaws.entryIndex sectors i (sectors.unitIndex spatial) p r a (unitBasis cylinders
      sectors spatial)).eval tensorators) ?_
  intro p r
  have he := (symmetricLaws.unitREquation_iff sectors unitorLaws i p r a tensorators).mp (ht.2.1 _ _ _ _)
  refine he.trans ?_
  simp only [unitRMatrix, SectorRepresentatives.SectorDecomposition.matrix, simpleDecomposition,
    Category.id_comp]

theorem pathR_middle (i j : sectors.Index)
    (a : FiberIndex cylinders sectors i) (b : FiberIndex cylinders sectors j) (m : sectors.Index)
      (z : FiberIndex cylinders sectors m) :
    symmetricLaws.pathR sectors tensorators i (sectors.unitIndex spatial) j a (unitBasis cylinders sectors
      spatial) b m z =
      symmetricLaws.tensoratorComponent sectors tensorators i j a b m z ≫ symmetricLaws.tensorMap (𝟙
        (sectors.rep i)) (symmetricLaws.unitLSector sectors unitorLaws j).hom := by
  rw [symmetricLaws.pathR_expand]
  refine sum_unit_entries sectors cylinders (symmetricLaws.fusionDecomposition sectors (sectors.unitIndex
    spatial) j)
    j (symmetricLaws.unitL_label sectors unitorLaws j) b (symmetricLaws.unitLSector sectors unitorLaws j).hom
    (fun k r => symmetricLaws.extendR sectors tensorators (symmetricLaws.pairObj sectors (sectors.unitIndex
      spatial) j) i k a r m z)
    (fun p r => (symmetricLaws.entryIndex sectors (sectors.unitIndex spatial) j p r (unitBasis cylinders
      sectors spatial) b).eval tensorators) ?_
  intro p r
  have he := (symmetricLaws.unitLEquation_iff sectors unitorLaws j p r b tensorators).mp (ht.1 _ _ _ _)
  refine he.trans ?_
  simp only [unitLMatrix, SectorRepresentatives.SectorDecomposition.matrix, simpleDecomposition,
    Category.id_comp]

theorem pathR_right (i j : sectors.Index)
    (a : FiberIndex cylinders sectors i) (b : FiberIndex cylinders sectors j) (m : sectors.Index)
      (z : FiberIndex cylinders sectors m) :
    symmetricLaws.pathR sectors tensorators i j (sectors.unitIndex spatial) a b (unitBasis cylinders sectors
      spatial) m z =
      symmetricLaws.tensoratorComponent sectors tensorators i j a b m z ≫ symmetricLaws.tensorMap (𝟙
        (sectors.rep i)) (symmetricLaws.unitRSector sectors unitorLaws j).hom := by
  rw [symmetricLaws.pathR_expand]
  refine sum_unit_entries sectors cylinders (symmetricLaws.fusionDecomposition sectors j (sectors.unitIndex
    spatial))
    j (symmetricLaws.unitR_label sectors unitorLaws j) b (symmetricLaws.unitRSector sectors unitorLaws j).hom
    (fun k r => symmetricLaws.extendR sectors tensorators (symmetricLaws.pairObj sectors j (sectors.unitIndex
      spatial)) i k a r m z)
    (fun p r => (symmetricLaws.entryIndex sectors j (sectors.unitIndex spatial) p r b (unitBasis cylinders
      sectors spatial)).eval tensorators) ?_
  intro p r
  have he := (symmetricLaws.unitREquation_iff sectors unitorLaws j p r b tensorators).mp (ht.2.1 _ _ _ _)
  refine he.trans ?_
  simp only [unitRMatrix, SectorRepresentatives.SectorDecomposition.matrix, simpleDecomposition,
    Category.id_comp]

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
