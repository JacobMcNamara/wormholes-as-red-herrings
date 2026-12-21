module

public import Wormholes.KernelInverse
public import Wormholes.InsertionChangeOfObject
public import Wormholes.ReferencePair

/-!
# The row identity φφ† = 1 for (9.11)

Apply completeness to the two input bases. The inclusions in (8.12)
and the insertions for the output basis are orthogonal.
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

namespace MorphismDiagrams

variable {κ : Type*} {Y : κ → ProjectorImage bordisms partitionFunction traceFolds}
  {B : κ → Type*} [∀ a, Fintype (B a)] {y : ∀ a, (Y a).HSProjector}

attribute [local irreducible] eval

/-- Orthogonal reference inclusions give orthogonal state pairings. -/
theorem referencePair_forward_orthogonal (diagrams : MorphismDiagrams Y B y)
    (cylinders : bordisms.CylinderSemigroup) (hi : sectors.IntegralSectorDimensions cylinders) (T : ∀ a,
      sectors.Resolution (Y a))
    {J J' O : ProjectorImage bordisms partitionFunction traceFolds} (f : J ⟶ O) (g : J' ⟶ O)
    (hfg : g ≫ imageDagger partitionFunction traceFolds f = 0) (p : diagrams.KernelIndex J)
      (q : diagrams.KernelIndex J') :
    diagrams.kernelOfHom cylinders hi T ((diagrams.referencePair cylinders hi f).forward p)
        ((diagrams.referencePair cylinders hi g).forward q) = 0 := by
  change star p.vector ⬝ᵥ (diagrams.eval cylinders hi T p.label q.label
      (imageDagger partitionFunction traceFolds (imageDagger partitionFunction traceFolds g ≫ q.morphism) ≫
        imageDagger partitionFunction traceFolds f ≫ p.morphism)).mulVec q.vector = 0
  rw [imageDagger_comp, imageDagger_invol]
  simp only [Category.assoc]
  rw [← Category.assoc g (imageDagger partitionFunction traceFolds f), hfg,
    Limits.zero_comp, Limits.comp_zero, map_zero, Matrix.zero_mulVec, dotProduct_zero]

end MorphismDiagrams

namespace BoundaryOps.SymmetricLaws

/-- Pairing two fusion reference maps cancels the common associator. -/
theorem fusion_reference_pair {I J O : ProjectorImage bordisms partitionFunction traceFolds}
    (i : I.HSProjector) (j : J.HSProjector) (o : O.HSProjector)
    (resolution : sectors.Resolution (symmetricLaws.prod I J)) (e f : resolution.pieces) :
    (symmetricLaws.tensorMap (resolution.incl e) (𝟙 O) ≫ (symmetricLaws.assocIso i j o).hom) ≫
        imageDagger partitionFunction traceFolds
          (symmetricLaws.tensorMap (resolution.incl f) (𝟙 O) ≫ (symmetricLaws.assocIso i j o).hom) =
      symmetricLaws.tensorMap (resolution.incl e ≫ resolution.retr f) (𝟙 O) := by
  simp only [imageDagger_comp, tensorMap, symmetricLaws.ketBoundaryIsos.partialComposition.dagger_tensorHom,
    imageDagger_id, ← resolution.retr_eq_dagger, ← symmetricLaws.assocIso_unitary, Category.assoc]
  rw [Iso.hom_inv_id_assoc, ← symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom_comp, Category.id_comp]

/-- Each fusion reference map is an isometry. -/
theorem fusion_reference_isometry {I J O : ProjectorImage bordisms partitionFunction traceFolds}
    (i : I.HSProjector) (j : J.HSProjector) (o : O.HSProjector)
    (resolution : sectors.Resolution (symmetricLaws.prod I J)) (e : resolution.pieces) :
    (symmetricLaws.tensorMap (resolution.incl e) (𝟙 O) ≫ (symmetricLaws.assocIso i j o).hom) ≫
        imageDagger partitionFunction traceFolds
          (symmetricLaws.tensorMap (resolution.incl e) (𝟙 O) ≫ (symmetricLaws.assocIso i j o).hom) = 𝟙 _ := by
  rw [symmetricLaws.fusion_reference_pair i j o resolution, resolution.incl_retr]
  exact symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom_id partitionFunction traceFolds cylinders
    symmetricLaws.coherent.gluing _ _

/-- Distinct fusion occurrences remain orthogonal after tensoring and associating. -/
theorem fusion_reference_orthogonal {I J O : ProjectorImage bordisms partitionFunction traceFolds}
    (i : I.HSProjector) (j : J.HSProjector) (o : O.HSProjector)
    (resolution : sectors.Resolution (symmetricLaws.prod I J)) (e f : resolution.pieces) (hef : e ≠ f) :
    (symmetricLaws.tensorMap (resolution.incl e) (𝟙 O) ≫ (symmetricLaws.assocIso i j o).hom) ≫
        imageDagger partitionFunction traceFolds
          (symmetricLaws.tensorMap (resolution.incl f) (𝟙 O) ≫ (symmetricLaws.assocIso i j o).hom) = 0 := by
  rw [symmetricLaws.fusion_reference_pair i j o resolution, resolution.incl_retr_zero e f hef]
  exact symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom_zero_left partitionFunction traceFolds
    cylinders symmetricLaws.coherent.gluing _

namespace SectorInsertions

variable {s : Finset (sectors.Index × sectors.Index)} (insertions : symmetricLaws.SectorInsertions sectors
  (symmetricLaws.sectorsInEquations sectors s))

open MorphismDiagrams

attribute [local irreducible] MorphismDiagrams.eval

/-- Completeness on the inputs and orthogonality on the outputs imply the row identity. -/
theorem kernelRows_of_orthonormal (unitorLaws : boundaryOps.UnitorLaws)
    (h : ∀ (i : sectors.Index) (hi : i ∈ symmetricLaws.sectorsInEquations sectors s),
      OrthonormalInsertions (insertions.basisAction unitorLaws i hi) (repHSProjector cylinders sectors i))
    (b : sectors.Index × sectors.Index) (hb : b ∈ s)
    (r t : sectors.OutputIndex cylinders symmetricLaws.ketBoundaryIsos.partialComposition
      symmetricLaws.coherent.gluing b.1 b.2)
    (p q : insertions.IndexAtBase) : insertions.kernelRows unitorLaws b r t p q := by
  let i := repHSProjector cylinders sectors b.1
  let j := repHSProjector cylinders sectors b.2
  let o := insertions.hsProjector insertions.empty
  let jo := symmetricLaws.prodHSProjector j o
  let ijo := symmetricLaws.prodHSProjector i jo
  let left := insertions.basisAction unitorLaws b.1 (symmetricLaws.sectorsInEquations_left sectors b hb)
  let right := insertions.basisAction unitorLaws b.2 (symmetricLaws.sectorsInEquations_right sectors b hb)
  let ref (e : symmetricLaws.FusionBasisIndex sectors b.1 b.2) :=
    symmetricLaws.tensorMap ((symmetricLaws.resolution sectors b.1 b.2).incl e)
      (𝟙 (insertions.obj insertions.empty)) ≫
      (symmetricLaws.assocIso i j o).hom
  let output (z : sectors.OutputIndex cylinders symmetricLaws.ketBoundaryIsos.partialComposition
    symmetricLaws.coherent.gluing b.1 b.2) :=
    insertions.basisAction unitorLaws (symmetricLaws.outputSector sectors b.1 b.2 z.1)
      (symmetricLaws.sectorsInEquations_output sectors b hb z.1) z.2
  let raised (z : sectors.OutputIndex cylinders symmetricLaws.ketBoundaryIsos.partialComposition
    symmetricLaws.coherent.gluing b.1 b.2)
      (p : insertions.IndexAtBase) := ((output z).adjointPair o ijo (ref z.1)).forward p
  have hr (e : symmetricLaws.FusionBasisIndex sectors b.1 b.2) :
      ref e ≫ imageDagger partitionFunction traceFolds (ref e) = 𝟙 _ :=
    symmetricLaws.fusion_reference_isometry i j o (symmetricLaws.resolution sectors b.1 b.2) e
  have ho (e f : symmetricLaws.FusionBasisIndex sectors b.1 b.2) (hef : e ≠ f) :
      ref e ≫ imageDagger partitionFunction traceFolds (ref f) = 0 :=
    symmetricLaws.fusion_reference_orthogonal i j o (symmetricLaws.resolution sectors b.1 b.2) e f hef
  have hs : (∑ c : sectors.InputIndex cylinders b.1 b.2,
      insertions.overlap ((insertions.pairAt unitorLaws ⟨b,r,c⟩).backward
        ((insertions.pairAt unitorLaws ⟨b,t,c⟩).forward p)) q) =
      insertions.diagrams.kernelOfHom cylinders (symmetricLaws.integralSectorDimensions sectors)
        insertions.resolution
        (raised t p) (raised r q) := by
    calc
      _ = ∑ c : sectors.InputIndex cylinders b.1 b.2,
          insertions.diagrams.kernelOfHom cylinders (symmetricLaws.integralSectorDimensions sectors)
            insertions.resolution
            (((right c.2).adjointPair o jo (𝟙 _)).backward
              (((left c.1).adjointPair jo ijo (𝟙 _)).backward (raised t p)))
            (((right c.2).adjointPair o jo (𝟙 _)).backward
              (((left c.1).adjointPair jo ijo (𝟙 _)).backward (raised r q))) := by
        apply Finset.sum_congr rfl
        intro c _
        unfold overlap
        refine ((insertions.pairAt unitorLaws ⟨b,r,c⟩).act_adjoint insertions.resolution
          (insertions.resolution insertions.empty) true _ q).trans ?_
        rw [insertions.pairAt_active unitorLaws _ hb, insertions.pairAt_active unitorLaws _ hb]
        rfl
      _ = _ := by
        rw [Fintype.sum_prod_type]
        calc
          _ = ∑ c : FiberIndex cylinders sectors b.1,
              insertions.diagrams.kernelOfHom cylinders (symmetricLaws.integralSectorDimensions sectors)
                insertions.resolution
                (((left c).adjointPair jo ijo (𝟙 _)).backward (raised t p))
                (((left c).adjointPair jo ijo (𝟙 _)).backward (raised r q)) := by
            apply Finset.sum_congr rfl
            intro c _
            exact (h b.2 (symmetricLaws.sectorsInEquations_right sectors b hb)).rows insertions.resolution o
              (((left c).adjointPair jo ijo (𝟙 _)).backward (raised t p))
              (((left c).adjointPair jo ijo (𝟙 _)).backward (raised r q))
          _ = _ := (h b.1 (symmetricLaws.sectorsInEquations_left sectors b hb)).rows insertions.resolution jo
            (raised t p) (raised r q)
  unfold kernelRows
  rw [hs]
  rcases r with ⟨er, cr⟩
  rcases t with ⟨et, ct⟩
  by_cases he : er = et
  · subst et
    change insertions.diagrams.kernelOfHom cylinders (symmetricLaws.integralSectorDimensions sectors)
      insertions.resolution
      (((insertions.basisAction unitorLaws (symmetricLaws.outputSector sectors b.1 b.2 er)
        (symmetricLaws.sectorsInEquations_output sectors b hb er) ct).adjointPair o ijo (ref er)).forward p)
      (((insertions.basisAction unitorLaws (symmetricLaws.outputSector sectors b.1 b.2 er)
        (symmetricLaws.sectorsInEquations_output sectors b hb er) cr).adjointPair o ijo (ref er)).forward q) = _
    rw [(h (symmetricLaws.outputSector sectors b.1 b.2 er) (symmetricLaws.sectorsInEquations_output sectors
      b hb er)).columns_of_unitary
      insertions.resolution o ijo (ref er) (hr er)]
    by_cases hc : cr = ct
    · subst ct
      simp only [ite_true, one_mul, overlap]
    · have hct : ct ≠ cr := Ne.symm hc
      have heq : (⟨er, cr⟩ : sectors.OutputIndex cylinders symmetricLaws.ketBoundaryIsos.partialComposition
        symmetricLaws.coherent.gluing b.1 b.2)
          ≠ ⟨er, ct⟩ := by simpa using hc
      simp only [hct, heq, ite_false, zero_mul]
  · change insertions.diagrams.kernelOfHom cylinders (symmetricLaws.integralSectorDimensions sectors)
      insertions.resolution
      (((output ⟨et,ct⟩).adjointPair o ijo (ref et)).forward p)
      (((output ⟨er,cr⟩).adjointPair o ijo (ref er)).forward q) = _
    rw [(output ⟨et,ct⟩).adjointPair_forward_factor
      (repHSProjector cylinders sectors (symmetricLaws.outputSector sectors b.1 b.2 et)) o ijo (ref et) p,
      (output ⟨er,cr⟩).adjointPair_forward_factor
      (repHSProjector cylinders sectors (symmetricLaws.outputSector sectors b.1 b.2 er)) o ijo (ref er) q,
      insertions.diagrams.referencePair_forward_orthogonal cylinders (symmetricLaws.integralSectorDimensions
        sectors)
        insertions.resolution (ref et) (ref er) (ho er et he)]
    have heq : (⟨er, cr⟩ : sectors.OutputIndex cylinders symmetricLaws.ketBoundaryIsos.partialComposition
      symmetricLaws.coherent.gluing b.1 b.2)
        ≠ ⟨et, ct⟩ := fun hh => he (congrArg Sigma.fst hh)
    simp only [heq, ite_false, zero_mul]

end SectorInsertions
end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
