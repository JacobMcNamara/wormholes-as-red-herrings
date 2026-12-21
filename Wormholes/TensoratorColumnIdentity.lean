module

public import Wormholes.KernelGram
public import Wormholes.ResolutionKernel

/-!
# The column identity φ†φ = 1 for (9.11)

Sum over the output basis using completeness of the insertions.
The decomposition (8.12) and orthogonality of the input insertions
then give the column identity.
-/

@[expose] public noncomputable section

open CategoryTheory Matrix
open scoped Classical Kronecker

namespace Wormholes.TracePairingData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} {symmetricLaws : boundaryOps.SymmetricLaws} {sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds}

namespace BoundaryOps.SymmetricLaws

/-- The resolution of two factors remains complete after tensoring and associating. -/
theorem fusion_reference_total {I J O : ProjectorImage bordisms partitionFunction traceFolds}
    (i : I.HSProjector) (j : J.HSProjector) (o : O.HSProjector) (resolution : sectors.Resolution
      (symmetricLaws.prod I J)) :
    (∑ e : resolution.pieces,
      imageDagger partitionFunction traceFolds (symmetricLaws.tensorMap (resolution.incl e) (𝟙 O) ≫
        (symmetricLaws.assocIso i j o).hom) ≫
        (symmetricLaws.tensorMap (resolution.incl e) (𝟙 O) ≫ (symmetricLaws.assocIso i j o).hom)) =
      𝟙 (symmetricLaws.prod I (symmetricLaws.prod J O)) := by
  simp only [imageDagger_comp, tensorMap, symmetricLaws.ketBoundaryIsos.partialComposition.dagger_tensorHom,
    imageDagger_id, ← resolution.retr_eq_dagger, ← symmetricLaws.assocIso_unitary, Category.assoc]
  simp only [← Category.assoc (symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom partitionFunction
    traceFolds cylinders symmetricLaws.coherent.gluing
    (resolution.retr _) (𝟙 O))]
  simp only [← symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom_comp, Category.id_comp]
  rw [← Preadditive.comp_sum, ← Preadditive.sum_comp,
    ← symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom_sum_left, resolution.total_id,
      symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom_id,
    Category.id_comp, Iso.inv_hom_id]

namespace SectorInsertions

variable {s : Finset (sectors.Index × sectors.Index)} (insertions : symmetricLaws.SectorInsertions sectors
  (symmetricLaws.sectorsInEquations sectors s))

open MorphismDiagrams

attribute [local irreducible] MorphismDiagrams.eval

/-- Orthonormality and completeness imply the column identity for each chosen block. -/
theorem kernelGram_of_orthonormal (unitorLaws : boundaryOps.UnitorLaws)
    (h : ∀ (i : sectors.Index) (hi : i ∈ symmetricLaws.sectorsInEquations sectors s),
      OrthonormalInsertions (insertions.basisAction unitorLaws i hi) (repHSProjector cylinders sectors i))
    (b : sectors.Index × sectors.Index) (hb : b ∈ s) (c d : sectors.InputIndex cylinders b.1 b.2)
    (p q : insertions.IndexAtBase) : insertions.kernelGram unitorLaws b c d p q := by
  let i := repHSProjector cylinders sectors b.1
  let j := repHSProjector cylinders sectors b.2
  let o := insertions.hsProjector insertions.empty
  let jo := symmetricLaws.prodHSProjector j o
  let ijo := symmetricLaws.prodHSProjector i jo
  let left := insertions.basisAction unitorLaws b.1 (symmetricLaws.sectorsInEquations_left sectors b hb)
  let right := insertions.basisAction unitorLaws b.2 (symmetricLaws.sectorsInEquations_right sectors b hb)
  let input (c : sectors.InputIndex cylinders b.1 b.2) (p : insertions.IndexAtBase) :=
    ((left c.1).adjointPair jo ijo (𝟙 _)).forward
      (((right c.2).adjointPair o jo (𝟙 _)).forward p)
  let r (e : symmetricLaws.FusionBasisIndex sectors b.1 b.2) :=
    symmetricLaws.tensorMap ((symmetricLaws.resolution sectors b.1 b.2).incl e)
      (𝟙 (insertions.obj insertions.empty)) ≫
      (symmetricLaws.assocIso i j o).hom
  have ht (e : symmetricLaws.FusionBasisIndex sectors b.1 b.2) :
      (∑ z : FiberIndex cylinders sectors (symmetricLaws.outputSector sectors b.1 b.2 e),
        insertions.overlap ((insertions.pairAt unitorLaws ⟨b, ⟨e,z⟩, d⟩).forward
          ((insertions.pairAt unitorLaws ⟨b, ⟨e,z⟩, c⟩).backward p)) q) =
        insertions.diagrams.kernelOfHom cylinders (symmetricLaws.integralSectorDimensions sectors)
          insertions.resolution
          ((insertions.diagrams.referencePair cylinders (symmetricLaws.integralSectorDimensions sectors)
            (r e)).backward (input c p))
          ((insertions.diagrams.referencePair cylinders (symmetricLaws.integralSectorDimensions sectors)
            (r e)).backward (input d q)) := by
    rw [← (h (symmetricLaws.outputSector sectors b.1 b.2 e) (symmetricLaws.sectorsInEquations_output sectors
      b hb e)).rows_reference
      o ijo (r e) insertions.resolution (input c p) (input d q)]
    apply Finset.sum_congr rfl
    intro z _
    unfold overlap
    rw [insertions.pairAt_active unitorLaws _ hb, insertions.pairAt_active unitorLaws _ hb,
      (insertions.entryAdjoints unitorLaws ⟨b, ⟨e,z⟩, d⟩ hb).adjoint]
    rfl
  unfold kernelGram
  rw [Fintype.sum_sigma]
  simp_rw [ht]
  refine (insertions.diagrams.kernelOfHom_reference_sum cylinders (symmetricLaws.integralSectorDimensions
    sectors) r
    (symmetricLaws.fusion_reference_total i j o (symmetricLaws.resolution sectors b.1 b.2)) insertions.resolution
    (input c p) (input d q)).trans ?_
  change insertions.diagrams.kernelOfHom cylinders (symmetricLaws.integralSectorDimensions sectors)
    insertions.resolution
    (((left c.1).adjointPair jo ijo (𝟙 _)).forward
      (((right c.2).adjointPair o jo (𝟙 _)).forward p))
    (((left d.1).adjointPair jo ijo (𝟙 _)).forward
      (((right d.2).adjointPair o jo (𝟙 _)).forward q)) = _
  rw [(h b.1 (symmetricLaws.sectorsInEquations_left sectors b hb)).columns insertions.resolution jo,
    (h b.2 (symmetricLaws.sectorsInEquations_right sectors b hb)).columns insertions.resolution o]
  by_cases h₁ : c.1 = d.1 <;> by_cases h₂ : c.2 = d.2 <;>
    simp only [h₁, h₂, Prod.ext_iff, and_self, and_false, false_and, ite_true,
      ite_false, one_mul, zero_mul]

end SectorInsertions
end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
