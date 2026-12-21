module

public import Wormholes.FusionPair
public import Wormholes.NormalizedKernelColumn
public import Wormholes.SectorsInEquations
public import Wormholes.UnitInsertion

/-!
# The adjoint pair associated to a matrix entry of φ^𝒵_{μν}

For inputs eₐ, e_b, a fusion basis vector p : ρ → μ ⊔ ν
and an output basis vector e_z, combine the insertions for μ,ν
with the adjoint insertion for ρ along p. This gives the operator
and adjoint used to model the matrix entry in row (p,z) and
column (a,b) of (9.11). For the tensor unit we use 1 ∈ ℂ.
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

/-- Use the canonical tensor-unit identification instead of a free
letter whenever the chosen basis belongs to the tensor unit. -/
def basisAction (unitorLaws : boundaryOps.UnitorLaws) (i : sectors.Index)
    (hi : i ∈ symmetricLaws.sectorsInEquations sectors s)
    (a : FiberIndex cylinders sectors i) : TensorInsertion symmetricLaws sectors (sectors.rep i)
      insertions.diagrams :=
  if h : i = sectors.unitIndex spatial then by
    subst i
    exact symmetricLaws.unitInsertion sectors unitorLaws insertions.diagrams 1
  else insertions.action i hi (Pi.single a 1)

theorem basisAction_nonunit (unitorLaws : boundaryOps.UnitorLaws) (i : sectors.Index)
    (hi : i ∈ symmetricLaws.sectorsInEquations sectors s)
    (a : FiberIndex cylinders sectors i) (hne : i ≠ sectors.unitIndex spatial) :
    insertions.basisAction unitorLaws i hi a = insertions.action i hi (Pi.single a 1) := by
  rw [basisAction, dite_eq_right hne]

theorem basisAction_unit (unitorLaws : boundaryOps.UnitorLaws)
    (hi : sectors.unitIndex spatial ∈ symmetricLaws.sectorsInEquations sectors s)
    (a : FiberIndex cylinders sectors (sectors.unitIndex spatial)) :
    insertions.basisAction unitorLaws (sectors.unitIndex spatial) hi a = symmetricLaws.unitInsertion sectors
      unitorLaws insertions.diagrams 1 := by
  rw [basisAction, dite_eq_left rfl]

abbrev EndPair := insertions.diagrams.AdjointPair cylinders (symmetricLaws.integralSectorDimensions sectors)
    (insertions.obj insertions.empty) (insertions.obj insertions.empty)

/-- Both operations act at the distinguished index. The map from ρ
to μ ⊔ ν is the inclusion of the summand specified by p in (8.12). -/
def entryAdjoints (unitorLaws : boundaryOps.UnitorLaws) (entryIndex : symmetricLaws.TensoratorEntryIndex
    sectors) (he : entryIndex.sectorPair ∈ s) : insertions.EndPair :=
  let p := entryIndex.sectorPair
  let l := symmetricLaws.outputSector sectors p.1 p.2 entryIndex.row.1
  let left := insertions.basisAction unitorLaws p.1 (symmetricLaws.sectorsInEquations_left sectors p he)
    entryIndex.col.1
  let right := insertions.basisAction unitorLaws p.2 (symmetricLaws.sectorsInEquations_right sectors p he)
    entryIndex.col.2
  let output := insertions.basisAction unitorLaws l (symmetricLaws.sectorsInEquations_output sectors p he
    entryIndex.row.1) entryIndex.row.2
  left.fusionPair right output (repHSProjector cylinders sectors p.1) (repHSProjector cylinders sectors p.2)
    (insertions.hsProjector insertions.empty) ((symmetricLaws.resolution sectors p.1 p.2).incl entryIndex.row.1)

theorem entryAdjoints_adjoint (unitorLaws : boundaryOps.UnitorLaws) (entryIndex :
    symmetricLaws.TensoratorEntryIndex sectors) (he : entryIndex.sectorPair ∈ s)
    (p q : insertions.diagrams.KernelIndex (insertions.obj insertions.empty)) :
    insertions.matrix.kernel (insertions.test ((insertions.entryAdjoints unitorLaws entryIndex he).forward p))
      (insertions.test q) =
      insertions.matrix.kernel (insertions.test p) (insertions.test ((insertions.entryAdjoints unitorLaws
        entryIndex he).backward q)) := by
  unfold matrix test
  rw [insertions.diagrams.testOf_kernel, insertions.diagrams.testOf_kernel]
  exact (insertions.entryAdjoints unitorLaws entryIndex he).adjoint insertions.resolution p q


end SectorInsertions
end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
