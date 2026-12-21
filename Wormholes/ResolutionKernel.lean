module

public import Wormholes.OrthonormalInsertions
public import Wormholes.DecompositionOfResolution

/-!
# Completeness of reference changes in the intrinsic state kernel
-/

@[expose] public noncomputable section

open CategoryTheory Matrix
open scoped Classical

namespace Wormholes.TracePairingData.MorphismDiagrams

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {partitionFunction :
    PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} {κ : Type*} {Y : κ → ProjectorImage bordisms partitionFunction traceFolds}
  {B : κ → Type*} [∀ a, Fintype (B a)] {y : ∀ a, (Y a).HSProjector}
  (diagrams : MorphismDiagrams Y B y) (cylinders : bordisms.CylinderSemigroup)
  {sectors : SectorRepresentatives bordisms partitionFunction traceFolds}
    (hi : sectors.IntegralSectorDimensions cylinders)

attribute [local irreducible] eval

/-- A finite resolution of the reference identity resolves every state-kernel pairing. -/
theorem kernelOfHom_reference_sum {ι : Type*} [Fintype ι]
    {O : ProjectorImage bordisms partitionFunction traceFolds} {J : ι →
      ProjectorImage bordisms partitionFunction traceFolds}
    (r : ∀ i, J i ⟶ O) (hr : ∑ i, imageDagger partitionFunction traceFolds (r i) ≫ r i = 𝟙 O)
    (T : ∀ a, sectors.Resolution (Y a)) (p q : diagrams.KernelIndex O) :
    (∑ i, diagrams.kernelOfHom cylinders hi T ((diagrams.referencePair cylinders hi (r i)).backward p)
      ((diagrams.referencePair cylinders hi (r i)).backward q)) = diagrams.kernelOfHom cylinders hi T p q := by
  change (∑ i, star p.vector ⬝ᵥ (diagrams.eval cylinders hi T p.label q.label
    (imageDagger partitionFunction traceFolds (r i ≫ q.morphism) ≫ (r i ≫ p.morphism))).mulVec q.vector) =
    star p.vector ⬝ᵥ (diagrams.eval cylinders hi T p.label q.label
      (imageDagger partitionFunction traceFolds q.morphism ≫ p.morphism)).mulVec q.vector
  simp only [imageDagger_comp, Category.assoc]
  rw [← dotProduct_sum, ← Matrix.sum_mulVec, ← map_sum]
  simp only [← Category.assoc]
  rw [← Preadditive.sum_comp]
  simp only [Category.assoc]
  rw [← Preadditive.comp_sum, hr, Category.comp_id]

namespace TensorInsertion

variable {diagrams cylinders hi} {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets} {symmetricLaws :
    boundaryOps.SymmetricLaws}
  {K J O : ProjectorImage bordisms partitionFunction traceFolds} (A : TensorInsertion symmetricLaws sectors
    K diagrams)
  (k : K.HSProjector) (j : J.HSProjector) (o : O.HSProjector)

/-- The backward reference factorization in the first kernel argument. -/
theorem adjointPair_backward_factor_left (r : symmetricLaws.prod K J ⟶ O)
    (T : ∀ a, sectors.Resolution (Y a)) (p : diagrams.KernelIndex O) (q : diagrams.KernelIndex J) :
    diagrams.kernelOfHom cylinders (symmetricLaws.integralSectorDimensions sectors) T ((A.adjointPair j o
      r).backward p) q =
      diagrams.kernelOfHom cylinders (symmetricLaws.integralSectorDimensions sectors) T
        ((A.adjointPair j (symmetricLaws.prodHSProjector k j) (𝟙 _)).backward
          ((diagrams.referencePair cylinders (symmetricLaws.integralSectorDimensions sectors) r).backward
            p)) q := by
  have h := congrArg star (A.adjointPair_backward_factor k j o r T q p)
  simpa only [diagrams.kernelOfHom_star cylinders (symmetricLaws.integralSectorDimensions sectors) T j] using h

end TensorInsertion

namespace OrthonormalInsertions

variable {diagrams cylinders hi} {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets} {symmetricLaws :
    boundaryOps.SymmetricLaws}
  {K J O : ProjectorImage bordisms partitionFunction traceFolds} {ι : Type*} [Fintype ι]
  {A : ι → TensorInsertion symmetricLaws sectors K diagrams} {k : K.HSProjector} (h : OrthonormalInsertions A k)

include h in
/-- Completeness of a letter basis after an arbitrary reference change. -/
theorem rows_reference (j : J.HSProjector) (o : O.HSProjector) (r : symmetricLaws.prod K J ⟶ O)
    (T : ∀ a, sectors.Resolution (Y a)) (p q : diagrams.KernelIndex O) :
    (∑ c, diagrams.kernelOfHom cylinders (symmetricLaws.integralSectorDimensions sectors) T
      (((A c).adjointPair j o r).backward p) (((A c).adjointPair j o r).backward q)) =
      diagrams.kernelOfHom cylinders (symmetricLaws.integralSectorDimensions sectors) T
        ((diagrams.referencePair cylinders (symmetricLaws.integralSectorDimensions sectors) r).backward p)
        ((diagrams.referencePair cylinders (symmetricLaws.integralSectorDimensions sectors) r).backward q) := by
  calc
    _ = ∑ c, diagrams.kernelOfHom cylinders (symmetricLaws.integralSectorDimensions sectors) T
        (((A c).adjointPair j (symmetricLaws.prodHSProjector k j) (𝟙 _)).backward
          ((diagrams.referencePair cylinders (symmetricLaws.integralSectorDimensions sectors) r).backward p))
        (((A c).adjointPair j (symmetricLaws.prodHSProjector k j) (𝟙 _)).backward
          ((diagrams.referencePair cylinders (symmetricLaws.integralSectorDimensions sectors) r).backward
            q)) := by
      apply Finset.sum_congr rfl
      intro c _
      rw [(A c).adjointPair_backward_factor_left k j o r T p,
        (A c).adjointPair_backward_factor k j o r T _ q]
    _ = _ := h.rows T j _ _

end OrthonormalInsertions
end Wormholes.TracePairingData.MorphismDiagrams
