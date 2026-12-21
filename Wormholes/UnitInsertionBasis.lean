module

public import Wormholes.OrthonormalInsertions
public import Wormholes.UnitCancellation
public import Wormholes.TensoratorEntryAdjoints

/-!
# The canonical basis of ℂ for the tensor unit

The forward and backward maps change the reference by a unitary. The
unit sector has a single basis coordinate, so the resulting column is
isometric and its range is complete.
-/

@[expose] public noncomputable section
open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

open MorphismDiagrams

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws) (sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds)

theorem unitInsertion_orthonormal (unitorLaws : boundaryOps.UnitorLaws) {ι : Type*}
    {Y : ι → ProjectorImage bordisms partitionFunction traceFolds} {B : ι → Type*} [∀ i, Fintype (B i)]
    {y : ∀ i, (Y i).HSProjector} (diagrams : MorphismDiagrams Y B y) :
    OrthonormalInsertions (fun _ : Fin (sectors.d cylinders (sectors.unitIndex spatial)) =>
      symmetricLaws.unitInsertion sectors unitorLaws diagrams 1)
      (repHSProjector cylinders sectors (sectors.unitIndex spatial)) where
  columns := by
    intro T J j c d p q
    have hcd : c = d := (unitBasis_unique sectors c).trans (unitBasis_unique sectors d).symm
    rw [ite_eq_left hcd, symmetricLaws.unitInsertion_forward, symmetricLaws.unitInsertion_forward]
    unfold MorphismDiagrams.kernelOfHom
    dsimp only
    rw [Category.comp_id, imageDagger_comp, imageDagger_invol,
      ← symmetricLaws.unitReference_unitary, Category.assoc, Iso.hom_inv_id_assoc]
  rows := by
    intro T J j p q
    let _ : Unique (Fin (sectors.d cylinders (sectors.unitIndex spatial))) :=
      ⟨⟨unitBasis cylinders sectors spatial⟩, unitBasis_unique sectors⟩
    rw [Fintype.sum_unique, symmetricLaws.unitInsertion_backward, symmetricLaws.unitInsertion_backward]
    unfold MorphismDiagrams.kernelOfHom
    dsimp only
    rw [Category.comp_id, imageDagger_comp, ← symmetricLaws.unitReference_unitary, Category.assoc,
      Iso.inv_hom_id_assoc]

namespace SectorInsertions

variable {symmetricLaws sectors} {s : Finset (sectors.Index × sectors.Index)}
  (insertions : symmetricLaws.SectorInsertions sectors (symmetricLaws.sectorsInEquations sectors s))

/-- The canonical action of the unit satisfies orthogonality and completeness. -/
theorem basisAction_orthonormal (unitorLaws : boundaryOps.UnitorLaws)
    (h : ∀ i hi, OrthonormalInsertions (fun c : Fin (sectors.d cylinders i) => insertions.action i hi
      (Pi.single c 1))
      (repHSProjector cylinders sectors i))
    (i : sectors.Index) (hi : i ∈ symmetricLaws.sectorsInEquations sectors s) :
    OrthonormalInsertions (insertions.basisAction unitorLaws i hi) (repHSProjector cylinders sectors i) := by
  by_cases he : i = sectors.unitIndex spatial
  · subst i
    rw [funext (insertions.basisAction_unit unitorLaws hi)]
    exact symmetricLaws.unitInsertion_orthonormal sectors unitorLaws insertions.diagrams
  · rw [funext (fun c => insertions.basisAction_nonunit unitorLaws i hi c he)]
    exact h i hi

end SectorInsertions
end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
