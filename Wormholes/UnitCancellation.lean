module

public import Wormholes.UnitInsertion
public import Wormholes.InsertionAdjoints

/-!
# Cancellation of the unit letter on individual states

The unit letter with scalar one changes only the reference of the
amplitude. Using the inverse canonical unit-reference isomorphism as
the contraction leaves every state unchanged in both directions.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws) (sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds)
  (unitorLaws : boundaryOps.UnitorLaws) {ι : Type*}
  {Y : ι → ProjectorImage bordisms partitionFunction traceFolds} {B : ι → Type*} [∀ i, Fintype (B i)]
  {y : ∀ i, (Y i).HSProjector} (diagrams : MorphismDiagrams Y B y)

section General

variable {J O : ProjectorImage bordisms partitionFunction traceFolds} (j : J.HSProjector) (o : O.HSProjector)
  (r : symmetricLaws.prod (sectors.rep (sectors.unitIndex spatial)) J ⟶ O)

/-- Forward application precomposes the amplitude by the adjoint reference
map and leaves the label and probe unchanged. -/
theorem unitInsertion_forward (p : diagrams.KernelIndex J) :
    ((symmetricLaws.unitInsertion sectors unitorLaws diagrams 1).adjointPair j o r).forward p =
      { label := p.label
        morphism := imageDagger partitionFunction traceFolds ((symmetricLaws.unitReference sectors unitorLaws
          j).hom ≫ r) ≫ p.morphism
        vector := p.vector } := by
  change ({ label := p.label
            morphism := imageDagger partitionFunction traceFolds ((symmetricLaws.unitReference sectors
              unitorLaws j).hom ≫ r) ≫ p.morphism
            vector := (1 : ℂ) • p.vector } : diagrams.KernelIndex O) = _
  rw [one_smul]

/-- Backward application precomposes the amplitude by the reference map
and leaves the label and probe unchanged. -/
theorem unitInsertion_backward (p : diagrams.KernelIndex O) :
    ((symmetricLaws.unitInsertion sectors unitorLaws diagrams 1).adjointPair j o r).backward p =
      { label := p.label
        morphism := ((symmetricLaws.unitReference sectors unitorLaws j).hom ≫ r) ≫ p.morphism
        vector := p.vector } := by
  change ({ label := p.label
            morphism := ((symmetricLaws.unitReference sectors unitorLaws j).hom ≫ r) ≫ p.morphism
            vector := star (1 : ℂ) • p.vector } : diagrams.KernelIndex J) = _
  rw [star_one, one_smul]

@[simp] theorem unitInsertion_forward_label (p : diagrams.KernelIndex J) :
    (((symmetricLaws.unitInsertion sectors unitorLaws diagrams 1).adjointPair j o r).forward p).label =
      p.label := rfl

@[simp] theorem unitInsertion_forward_amp (p : diagrams.KernelIndex J) :
    (((symmetricLaws.unitInsertion sectors unitorLaws diagrams 1).adjointPair j o r).forward p).morphism =
      imageDagger partitionFunction traceFolds ((symmetricLaws.unitReference sectors unitorLaws j).hom ≫
        r) ≫ p.morphism := rfl

@[simp] theorem unitInsertion_forward_vector (p : diagrams.KernelIndex J) :
    (((symmetricLaws.unitInsertion sectors unitorLaws diagrams 1).adjointPair j o r).forward p).vector =
      p.vector := by
  change (1 : ℂ) • p.vector = p.vector
  exact one_smul ℂ p.vector

@[simp] theorem unitInsertion_backward_label (p : diagrams.KernelIndex O) :
    (((symmetricLaws.unitInsertion sectors unitorLaws diagrams 1).adjointPair j o r).backward p).label =
      p.label := rfl

@[simp] theorem unitInsertion_backward_amp (p : diagrams.KernelIndex O) :
    (((symmetricLaws.unitInsertion sectors unitorLaws diagrams 1).adjointPair j o r).backward p).morphism =
      ((symmetricLaws.unitReference sectors unitorLaws j).hom ≫ r) ≫ p.morphism := rfl

@[simp] theorem unitInsertion_backward_vector (p : diagrams.KernelIndex O) :
    (((symmetricLaws.unitInsertion sectors unitorLaws diagrams 1).adjointPair j o r).backward p).vector =
      p.vector := by
  change star (1 : ℂ) • p.vector = p.vector
  rw [star_one, one_smul]

end General

variable {J : ProjectorImage bordisms partitionFunction traceFolds} (j o : J.HSProjector)

/-- Contracting with the inverse unit-reference map cancels the forward
unit letter on every individual state. -/
@[simp] theorem unitInsertion_forward_cancel (p : diagrams.KernelIndex J) :
    ((symmetricLaws.unitInsertion sectors unitorLaws diagrams 1).adjointPair j o (symmetricLaws.unitReference
      sectors unitorLaws j).inv).forward p = p := by
  rw [symmetricLaws.unitInsertion_forward]
  simp only [Iso.hom_inv_id, imageDagger_id, Category.id_comp]

/-- The same canonical contraction cancels the backward unit letter. -/
@[simp] theorem unitInsertion_backward_cancel (p : diagrams.KernelIndex J) :
    ((symmetricLaws.unitInsertion sectors unitorLaws diagrams 1).adjointPair j o (symmetricLaws.unitReference
      sectors unitorLaws j).inv).backward p = p := by
  rw [symmetricLaws.unitInsertion_backward]
  simp only [Iso.hom_inv_id, Category.id_comp]

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
