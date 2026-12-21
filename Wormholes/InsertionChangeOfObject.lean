module

public import Wormholes.OrthonormalInsertions

/-!
# Orthonormal insertions under a change of object

The column identity uses only preservation of the forward reference
pairing; the row identity uses only preservation of the backward pairing.
Backward naturality is expressed in all kernel pairings, without
asserting equality of individual states.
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

attribute [local irreducible] eval

section Reference

variable (diagrams : MorphismDiagrams Y B y) (cylinders : bordisms.CylinderSemigroup)
  {sectors : SectorRepresentatives bordisms partitionFunction traceFolds}
    (hi : sectors.IntegralSectorDimensions cylinders)
  (T : ∀ a, sectors.Resolution (Y a)) {J O : ProjectorImage bordisms partitionFunction traceFolds}

/-- A one-sided unitary reference map preserves forward state pairings. -/
theorem referencePair_forward_kernel (f : J ⟶ O)
    (hf : f ≫ imageDagger partitionFunction traceFolds f = 𝟙 J) (p q : diagrams.KernelIndex J) :
    diagrams.kernelOfHom cylinders hi T ((diagrams.referencePair cylinders hi f).forward p)
        ((diagrams.referencePair cylinders hi f).forward q) = diagrams.kernelOfHom cylinders hi T p q := by
  change star p.vector ⬝ᵥ (diagrams.eval cylinders hi T p.label q.label
      (imageDagger partitionFunction traceFolds (imageDagger partitionFunction traceFolds f ≫ q.morphism) ≫
        imageDagger partitionFunction traceFolds f ≫ p.morphism)).mulVec q.vector = _
  rw [imageDagger_comp, imageDagger_invol]
  simp only [Category.assoc]
  rw [← Category.assoc f (imageDagger partitionFunction traceFolds f), hf, Category.id_comp]
  rfl

/-- The opposite one-sided condition preserves backward state pairings. -/
theorem referencePair_backward_kernel (f : J ⟶ O)
    (hf : imageDagger partitionFunction traceFolds f ≫ f = 𝟙 O) (p q : diagrams.KernelIndex O) :
    diagrams.kernelOfHom cylinders hi T ((diagrams.referencePair cylinders hi f).backward p)
        ((diagrams.referencePair cylinders hi f).backward q) = diagrams.kernelOfHom cylinders hi T p q := by
  have h := diagrams.referencePair_forward_kernel cylinders hi T (imageDagger partitionFunction traceFolds f)
    (by simpa only [imageDagger_invol] using hf) p q
  simpa only [referencePair_dagger_forward] using h

end Reference

variable {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders :
  bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets} {symmetricLaws :
    boundaryOps.SymmetricLaws}
  {sectors : SectorRepresentatives bordisms partitionFunction traceFolds}
    {K : ProjectorImage bordisms partitionFunction traceFolds} {diagrams : MorphismDiagrams Y B y}

namespace TensorInsertion

variable (A : TensorInsertion symmetricLaws sectors K diagrams) (k : K.HSProjector)
  {J O : ProjectorImage bordisms partitionFunction traceFolds} (j : J.HSProjector) (o : O.HSProjector)

/-- Backward universal operations commute with reference change in every
kernel pairing, as the adjoint of forward naturality. -/
theorem adjointPair_backward_reference (f : J ⟶ O)
    (T : ∀ a, sectors.Resolution (Y a)) (p : diagrams.KernelIndex J) (q : diagrams.KernelIndex
      (symmetricLaws.prod K O)) :
    diagrams.kernelOfHom cylinders (symmetricLaws.integralSectorDimensions sectors) T p
        ((diagrams.referencePair cylinders (symmetricLaws.integralSectorDimensions sectors) f).backward
          ((A.adjointPair o (symmetricLaws.prodHSProjector k o) (𝟙 _)).backward q)) =
      diagrams.kernelOfHom cylinders (symmetricLaws.integralSectorDimensions sectors) T p
        ((A.adjointPair j (symmetricLaws.prodHSProjector k j) (𝟙 _)).backward
          ((diagrams.referencePair cylinders (symmetricLaws.integralSectorDimensions sectors)
            (symmetricLaws.tensorMap (𝟙 K) f)).backward q)) := by
  rw [← (diagrams.referencePair cylinders (symmetricLaws.integralSectorDimensions sectors) f).adjoint,
    ← (A.adjointPair o (symmetricLaws.prodHSProjector k o) (𝟙 _)).adjoint,
    A.adjointPair_forward_reference k j o f p,
    (diagrams.referencePair cylinders (symmetricLaws.integralSectorDimensions sectors)
      (symmetricLaws.tensorMap (𝟙 K) f)).adjoint,
    (A.adjointPair j (symmetricLaws.prodHSProjector k j) (𝟙 _)).adjoint]

end TensorInsertion

namespace OrthonormalInsertions

variable {ι₀ : Type*} [Fintype ι₀]
  {A : ι₀ → TensorInsertion symmetricLaws sectors K diagrams} {k : K.HSProjector} (h : OrthonormalInsertions A k)

include h

/-- Orthogonal columns transport through a reference map with `r r† = 1`. -/
theorem columns_of_unitary (T : ∀ a, sectors.Resolution (Y a))
    {J O : ProjectorImage bordisms partitionFunction traceFolds} (j : J.HSProjector) (o : O.HSProjector)
    (r : symmetricLaws.prod K J ⟶ O) (hu : r ≫ imageDagger partitionFunction traceFolds r =
      𝟙 (symmetricLaws.prod K J))
    (c d : ι₀) (p q : diagrams.KernelIndex J) :
    diagrams.kernelOfHom cylinders (symmetricLaws.integralSectorDimensions sectors) T
        (((A c).adjointPair j o r).forward p) (((A d).adjointPair j o r).forward q) =
      if c = d then diagrams.kernelOfHom cylinders (symmetricLaws.integralSectorDimensions sectors) T p
        q else 0 := by
  rw [(A c).adjointPair_forward_factor k j o r p, (A d).adjointPair_forward_factor k j o r q,
    diagrams.referencePair_forward_kernel cylinders (symmetricLaws.integralSectorDimensions sectors) T r hu]
  exact h.columns T j c d p q

/-- Complete rows transport through a reference map with `r† r = 1`. -/
theorem rows_of_unitary (T : ∀ a, sectors.Resolution (Y a))
    {J O : ProjectorImage bordisms partitionFunction traceFolds} (j : J.HSProjector) (o : O.HSProjector)
    (r : symmetricLaws.prod K J ⟶ O) (hv : imageDagger partitionFunction traceFolds r ≫ r = 𝟙 O)
    (p q : diagrams.KernelIndex O) :
    (∑ c : ι₀, diagrams.kernelOfHom cylinders (symmetricLaws.integralSectorDimensions sectors) T
      (((A c).adjointPair j o r).backward p) (((A c).adjointPair j o r).backward q)) =
      diagrams.kernelOfHom cylinders (symmetricLaws.integralSectorDimensions sectors) T p q := by
  have he (c : ι₀) :
      diagrams.kernelOfHom cylinders (symmetricLaws.integralSectorDimensions sectors) T
          (((A c).adjointPair j o r).backward p) (((A c).adjointPair j o r).backward q) =
        diagrams.kernelOfHom cylinders (symmetricLaws.integralSectorDimensions sectors) T
          (((A c).adjointPair j (symmetricLaws.prodHSProjector k j) (𝟙 _)).backward
            ((diagrams.referencePair cylinders (symmetricLaws.integralSectorDimensions sectors) r).backward p))
          (((A c).adjointPair j (symmetricLaws.prodHSProjector k j) (𝟙 _)).backward
            ((diagrams.referencePair cylinders (symmetricLaws.integralSectorDimensions sectors) r).backward
              q)) := by
    rw [(A c).adjointPair_backward_factor k j o r T]
    apply star_injective
    rw [diagrams.kernelOfHom_star cylinders (symmetricLaws.integralSectorDimensions sectors) T j,
      diagrams.kernelOfHom_star cylinders (symmetricLaws.integralSectorDimensions sectors) T j]
    exact (A c).adjointPair_backward_factor k j o r T _ p
  calc
    _ = ∑ c : ι₀, diagrams.kernelOfHom cylinders (symmetricLaws.integralSectorDimensions sectors) T
        (((A c).adjointPair j (symmetricLaws.prodHSProjector k j) (𝟙 _)).backward
          ((diagrams.referencePair cylinders (symmetricLaws.integralSectorDimensions sectors) r).backward p))
        (((A c).adjointPair j (symmetricLaws.prodHSProjector k j) (𝟙 _)).backward
          ((diagrams.referencePair cylinders (symmetricLaws.integralSectorDimensions sectors) r).backward q)) :=
      Finset.sum_congr rfl (fun c _ => he c)
    _ = _ := (h.rows T j _ _).trans
      (diagrams.referencePair_backward_kernel cylinders (symmetricLaws.integralSectorDimensions sectors) T
        r hv p q)

/-- Orthogonality persists after an isometric change of input reference
before the insertion. -/
theorem columns_of_isometry (T : ∀ a, sectors.Resolution (Y a))
    {J J' : ProjectorImage bordisms partitionFunction traceFolds} (_j : J.HSProjector) (j' : J'.HSProjector)
    (f : J ⟶ J') (hf : f ≫ imageDagger partitionFunction traceFolds f = 𝟙 J)
    (c d : ι₀) (p q : diagrams.KernelIndex J) :
    diagrams.kernelOfHom cylinders (symmetricLaws.integralSectorDimensions sectors) T
        (((A c).adjointPair j' (symmetricLaws.prodHSProjector k j') (𝟙 _)).forward
          ((diagrams.referencePair cylinders (symmetricLaws.integralSectorDimensions sectors) f).forward p))
        (((A d).adjointPair j' (symmetricLaws.prodHSProjector k j') (𝟙 _)).forward
          ((diagrams.referencePair cylinders (symmetricLaws.integralSectorDimensions sectors) f).forward q)) =
      if c = d then diagrams.kernelOfHom cylinders (symmetricLaws.integralSectorDimensions sectors) T p
        q else 0 := by
  rw [h.columns T j', diagrams.referencePair_forward_kernel cylinders (symmetricLaws.integralSectorDimensions
    sectors) T f hf]

/-- Equivalently, the same isometric change can be made after the insertion
by tensoring the reference map with the identity on the inserted factor. -/
theorem columns_reference (T : ∀ a, sectors.Resolution (Y a))
    {J J' : ProjectorImage bordisms partitionFunction traceFolds} (j : J.HSProjector) (j' : J'.HSProjector)
    (f : J ⟶ J') (hf : f ≫ imageDagger partitionFunction traceFolds f = 𝟙 J)
    (c d : ι₀) (p q : diagrams.KernelIndex J) :
    diagrams.kernelOfHom cylinders (symmetricLaws.integralSectorDimensions sectors) T
        ((diagrams.referencePair cylinders (symmetricLaws.integralSectorDimensions sectors)
          (symmetricLaws.tensorMap (𝟙 K) f)).forward
          (((A c).adjointPair j (symmetricLaws.prodHSProjector k j) (𝟙 _)).forward p))
        ((diagrams.referencePair cylinders (symmetricLaws.integralSectorDimensions sectors)
          (symmetricLaws.tensorMap (𝟙 K) f)).forward
          (((A d).adjointPair j (symmetricLaws.prodHSProjector k j) (𝟙 _)).forward q)) =
      if c = d then diagrams.kernelOfHom cylinders (symmetricLaws.integralSectorDimensions sectors) T p
        q else 0 := by
  rw [← (A c).adjointPair_forward_reference k j j' f p,
    ← (A d).adjointPair_forward_reference k j j' f q]
  exact h.columns_of_isometry T j j' f hf c d p q

end OrthonormalInsertions
end Wormholes.TracePairingData.MorphismDiagrams
