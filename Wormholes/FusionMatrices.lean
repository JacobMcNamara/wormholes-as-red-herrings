module

public import Wormholes.FusionIsos
public import Wormholes.DecompositionOfResolution
public import Wormholes.TensorFrames

/-!
# The structural isomorphisms of fusion in coordinates

Use the bases of the fusion Hilbert spaces from (8.12).
For (μ ⊔ ν) ⊔ ρ an index consists of a summand of μ ⊔ ν
and a summand obtained by fusing it with ρ. For μ ⊔ (ν ⊔ ρ)
the order of fusion is reversed. The associator is the unitary
matrix between these decompositions. The symmetry and unitors
have analogous matrices.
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

def simpleDecomposition (i : sectors.Index) : sectors.SectorDecomposition (sectors.rep i) where
  Index := Unit
  finite := inferInstance
  sectorIndex _ := i
  incl _ := 𝟙 _
  retr _ := 𝟙 _
  retr_eq_dagger _ := (imageDagger_id _ _ _).symm
  incl_retr _ := Category.id_comp _
  incl_retr_zero p q h := (h (Subsingleton.elim p q)).elim
  total_id := by simp

abbrev fusionDecomposition (i j : sectors.Index) : sectors.SectorDecomposition (symmetricLaws.pairObj sectors
    i j) :=
  (symmetricLaws.resolution sectors i j).decomposition

abbrev leftDecomposition (i j k : sectors.Index) : sectors.SectorDecomposition (symmetricLaws.prod
    (symmetricLaws.pairObj sectors i j) (sectors.rep k)) :=
  (symmetricLaws.fusionDecomposition sectors i j).tensorRight symmetricLaws.ketBoundaryIsos.partialComposition
    cylinders symmetricLaws.coherent.gluing (sectors.rep k)
    (fun p => symmetricLaws.fusionDecomposition sectors (symmetricLaws.outputSector sectors i j p) k)

abbrev rightDecomposition (i j k : sectors.Index) : sectors.SectorDecomposition (symmetricLaws.prod
    (sectors.rep i) (symmetricLaws.pairObj sectors j k)) :=
  (symmetricLaws.fusionDecomposition sectors j k).tensorLeft symmetricLaws.ketBoundaryIsos.partialComposition
    cylinders symmetricLaws.coherent.gluing (sectors.rep i)
    (fun p => symmetricLaws.fusionDecomposition sectors i (symmetricLaws.outputSector sectors j k p))

abbrev LeftPaths (i j k : sectors.Index) :=
  Σ p : symmetricLaws.FusionBasisIndex sectors i j, symmetricLaws.FusionBasisIndex sectors
    (symmetricLaws.outputSector sectors i j p) k

abbrev RightPaths (i j k : sectors.Index) :=
  Σ p : symmetricLaws.FusionBasisIndex sectors j k, symmetricLaws.FusionBasisIndex sectors i
    (symmetricLaws.outputSector sectors j k p)

def swapMatrix (i j : sectors.Index) :=
  (symmetricLaws.fusionDecomposition sectors i j).matrix cylinders (symmetricLaws.fusionDecomposition sectors
    j i) (symmetricLaws.swapSector sectors i j).hom

def assocMatrix (i j k : sectors.Index) :=
  (symmetricLaws.leftDecomposition sectors i j k).matrix cylinders (symmetricLaws.rightDecomposition sectors
    i j k) (symmetricLaws.assocSector sectors i j k).hom

theorem swapMatrix_unitary (i j : sectors.Index) :
    (symmetricLaws.swapMatrix sectors i j).conjTranspose * symmetricLaws.swapMatrix sectors i j = 1 ∧
      symmetricLaws.swapMatrix sectors i j * (symmetricLaws.swapMatrix sectors i j).conjTranspose = 1 :=
  (symmetricLaws.fusionDecomposition sectors i j).matrix_unitary cylinders (symmetricLaws.fusionDecomposition
    sectors j i)
    (symmetricLaws.swapSector sectors i j) (symmetricLaws.swapSector_unitary sectors i j)

theorem assocMatrix_unitary (i j k : sectors.Index) :
    (symmetricLaws.assocMatrix sectors i j k).conjTranspose * symmetricLaws.assocMatrix sectors i j k = 1 ∧
      symmetricLaws.assocMatrix sectors i j k * (symmetricLaws.assocMatrix sectors i j k).conjTranspose = 1 :=
  (symmetricLaws.leftDecomposition sectors i j k).matrix_unitary cylinders (symmetricLaws.rightDecomposition
    sectors i j k)
    (symmetricLaws.assocSector sectors i j k) (symmetricLaws.assocSector_unitary sectors i j k)

theorem swapMatrix_zero (i j : sectors.Index) (q : symmetricLaws.FusionBasisIndex sectors j i)
    (p : symmetricLaws.FusionBasisIndex sectors i j)
    (hne : symmetricLaws.outputSector sectors i j p ≠ symmetricLaws.outputSector sectors j i q) :
    symmetricLaws.swapMatrix sectors i j q p = 0 :=
  sectors.scalar_ne cylinders hne _

theorem assocMatrix_zero (i j k : sectors.Index) (q : symmetricLaws.RightPaths sectors i j k)
    (p : symmetricLaws.LeftPaths sectors i j k)
    (hne : symmetricLaws.outputSector sectors (symmetricLaws.outputSector sectors i j p.1) k p.2 ≠
      symmetricLaws.outputSector sectors i (symmetricLaws.outputSector sectors j k q.1) q.2) :
    symmetricLaws.assocMatrix sectors i j k q p = 0 :=
  sectors.scalar_ne cylinders hne _

variable (unitorLaws : boundaryOps.UnitorLaws)

def unitLMatrix (unitorLaws : boundaryOps.UnitorLaws) (i : sectors.Index) :=
  (simpleDecomposition sectors i).matrix cylinders (symmetricLaws.fusionDecomposition sectors
    (sectors.unitIndex spatial) i) (symmetricLaws.unitLSector sectors unitorLaws i).hom

theorem unitLMatrix_unitary (i : sectors.Index) :
    (symmetricLaws.unitLMatrix sectors unitorLaws i).conjTranspose * symmetricLaws.unitLMatrix sectors
      unitorLaws i = 1 ∧
      symmetricLaws.unitLMatrix sectors unitorLaws i * (symmetricLaws.unitLMatrix sectors unitorLaws
        i).conjTranspose = 1 :=
  (simpleDecomposition sectors i).matrix_unitary cylinders (symmetricLaws.fusionDecomposition sectors
    (sectors.unitIndex spatial) i)
    (symmetricLaws.unitLSector sectors unitorLaws i) (symmetricLaws.unitLSector_unitary sectors unitorLaws i)

def unitRMatrix (unitorLaws : boundaryOps.UnitorLaws) (i : sectors.Index) :=
  (simpleDecomposition sectors i).matrix cylinders (symmetricLaws.fusionDecomposition sectors i
    (sectors.unitIndex spatial)) (symmetricLaws.unitRSector sectors unitorLaws i).hom

theorem unitRMatrix_unitary (i : sectors.Index) :
    (symmetricLaws.unitRMatrix sectors unitorLaws i).conjTranspose * symmetricLaws.unitRMatrix sectors
      unitorLaws i = 1 ∧
      symmetricLaws.unitRMatrix sectors unitorLaws i * (symmetricLaws.unitRMatrix sectors unitorLaws
        i).conjTranspose = 1 :=
  (simpleDecomposition sectors i).matrix_unitary cylinders (symmetricLaws.fusionDecomposition sectors i
    (sectors.unitIndex spatial))
    (symmetricLaws.unitRSector sectors unitorLaws i) (symmetricLaws.unitRSector_unitary sectors unitorLaws i)

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
