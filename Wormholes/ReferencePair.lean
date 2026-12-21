module

public import Wormholes.InsertionAdjoints

/-!
# Adjoint pairs for changes of reference object

A supported reference map acts by precomposition with its adjoint in
the forward direction and with the map itself in the backward direction.
General letter operations factor through their universal reference,
pointwise forwards and in every kernel pairing backwards.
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
  {J O N : ProjectorImage bordisms partitionFunction traceFolds}

attribute [local irreducible] eval

/-- Change the reference of an amplitude, retaining its label and probe. -/
def referencePair (f : J ⟶ O) : diagrams.AdjointPair cylinders hi J O where
  forward p := ⟨p.label, imageDagger partitionFunction traceFolds f ≫ p.morphism, p.vector⟩
  backward p := ⟨p.label, f ≫ p.morphism, p.vector⟩
  adjoint := by
    intro T p q
    change star p.vector ⬝ᵥ
        (diagrams.eval cylinders hi T p.label q.label
          (imageDagger partitionFunction traceFolds q.morphism ≫ imageDagger partitionFunction traceFolds f ≫
            p.morphism)).mulVec q.vector =
      star p.vector ⬝ᵥ
        (diagrams.eval cylinders hi T p.label q.label
          (imageDagger partitionFunction traceFolds (f ≫ q.morphism) ≫ p.morphism)).mulVec q.vector
    rw [imageDagger_comp, Category.assoc]

@[simp] theorem referencePair_forward_label (f : J ⟶ O) (p : diagrams.KernelIndex J) :
    ((diagrams.referencePair cylinders hi f).forward p).label = p.label := rfl

@[simp] theorem referencePair_forward_morphism (f : J ⟶ O) (p : diagrams.KernelIndex J) :
    ((diagrams.referencePair cylinders hi f).forward p).morphism = imageDagger partitionFunction traceFolds f ≫
      p.morphism := rfl

@[simp] theorem referencePair_forward_vector (f : J ⟶ O) (p : diagrams.KernelIndex J) :
    ((diagrams.referencePair cylinders hi f).forward p).vector = p.vector := rfl

@[simp] theorem referencePair_backward_label (f : J ⟶ O) (p : diagrams.KernelIndex O) :
    ((diagrams.referencePair cylinders hi f).backward p).label = p.label := rfl

@[simp] theorem referencePair_backward_morphism (f : J ⟶ O) (p : diagrams.KernelIndex O) :
    ((diagrams.referencePair cylinders hi f).backward p).morphism = f ≫ p.morphism := rfl

@[simp] theorem referencePair_backward_vector (f : J ⟶ O) (p : diagrams.KernelIndex O) :
    ((diagrams.referencePair cylinders hi f).backward p).vector = p.vector := rfl

@[simp] theorem referencePair_id_forward (p : diagrams.KernelIndex J) :
    (diagrams.referencePair cylinders hi (𝟙 J)).forward p = p := by
  change (⟨p.label, imageDagger partitionFunction traceFolds (𝟙 J) ≫ p.morphism, p.vector⟩ :
    diagrams.KernelIndex J) = p
  rw [imageDagger_id, Category.id_comp]

@[simp] theorem referencePair_id_backward (p : diagrams.KernelIndex J) :
    (diagrams.referencePair cylinders hi (𝟙 J)).backward p = p := by
  change (⟨p.label, 𝟙 J ≫ p.morphism, p.vector⟩ : diagrams.KernelIndex J) = p
  rw [Category.id_comp]

@[simp] theorem referencePair_comp_forward (f : J ⟶ O) (g : O ⟶ N) (p : diagrams.KernelIndex J) :
    (diagrams.referencePair cylinders hi (f ≫ g)).forward p =
      (diagrams.referencePair cylinders hi g).forward ((diagrams.referencePair cylinders hi f).forward p) := by
  change (⟨p.label, imageDagger partitionFunction traceFolds (f ≫ g) ≫ p.morphism, p.vector⟩ :
    diagrams.KernelIndex N) =
    ⟨p.label, imageDagger partitionFunction traceFolds g ≫ imageDagger partitionFunction traceFolds f ≫
      p.morphism, p.vector⟩
  rw [imageDagger_comp, Category.assoc]

@[simp] theorem referencePair_comp_backward (f : J ⟶ O) (g : O ⟶ N) (p : diagrams.KernelIndex N) :
    (diagrams.referencePair cylinders hi (f ≫ g)).backward p =
      (diagrams.referencePair cylinders hi f).backward ((diagrams.referencePair cylinders hi g).backward p) := by
  change (⟨p.label, (f ≫ g) ≫ p.morphism, p.vector⟩ : diagrams.KernelIndex J) =
    ⟨p.label, f ≫ g ≫ p.morphism, p.vector⟩
  rw [Category.assoc]

@[simp] theorem referencePair_dagger_forward (f : J ⟶ O) (p : diagrams.KernelIndex O) :
    (diagrams.referencePair cylinders hi (imageDagger partitionFunction traceFolds f)).forward p =
      (diagrams.referencePair cylinders hi f).backward p := by
  change (⟨p.label, imageDagger partitionFunction traceFolds (imageDagger partitionFunction traceFolds f) ≫
    p.morphism, p.vector⟩ :
    diagrams.KernelIndex J) = ⟨p.label, f ≫ p.morphism, p.vector⟩
  rw [imageDagger_invol]

@[simp] theorem referencePair_dagger_backward (f : J ⟶ O) (p : diagrams.KernelIndex J) :
    (diagrams.referencePair cylinders hi (imageDagger partitionFunction traceFolds f)).backward p =
      (diagrams.referencePair cylinders hi f).forward p := rfl

namespace TensorInsertion

variable {diagrams cylinders} {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets} {symmetricLaws :
    boundaryOps.SymmetricLaws}
  {K : ProjectorImage bordisms partitionFunction traceFolds} (A : TensorInsertion symmetricLaws sectors K
    diagrams)
  (k : K.HSProjector) (j : J.HSProjector) (o : O.HSProjector)

/-- Every forward operation is its universal operation followed by a
change of reference. This equality holds on individual states. -/
theorem adjointPair_forward_factor (r : symmetricLaws.prod K J ⟶ O) (p : diagrams.KernelIndex J) :
    (A.adjointPair j o r).forward p =
      (diagrams.referencePair cylinders (symmetricLaws.integralSectorDimensions sectors) r).forward
        ((A.adjointPair j (symmetricLaws.prodHSProjector k j) (𝟙 _)).forward p) := by
  have h := A.natural j (symmetricLaws.prodHSProjector k j) j o (𝟙 _) r (𝟙 J)
    (imageDagger partitionFunction traceFolds r) (by
      simp only [imageDagger_id, imageDagger_invol,
        BoundaryOps.SymmetricLaws.tensorMap, TensorData.PartialComposition.tensorHom_id,
        Category.id_comp]) p.label p.morphism
  simp only [Category.id_comp] at h
  change (⟨A.withFactor p.label, A.insertHom j o r p.label p.morphism, A.insertVector p.label p.vector⟩ :
    diagrams.KernelIndex O) =
    ⟨A.withFactor p.label, imageDagger partitionFunction traceFolds r ≫
      A.insertHom j (symmetricLaws.prodHSProjector k j) (𝟙 _) p.label p.morphism,
        A.insertVector p.label p.vector⟩
  rw [h]

/-- The backward factorization holds against every test state in the
intrinsic kernel, for every resolution of the target family. -/
theorem adjointPair_backward_factor (r : symmetricLaws.prod K J ⟶ O)
    (T : ∀ a, sectors.Resolution (Y a)) (p : diagrams.KernelIndex J) (q : diagrams.KernelIndex O) :
    diagrams.kernelOfHom cylinders (symmetricLaws.integralSectorDimensions sectors) T p ((A.adjointPair j o
      r).backward q) =
      diagrams.kernelOfHom cylinders (symmetricLaws.integralSectorDimensions sectors) T p
        ((A.adjointPair j (symmetricLaws.prodHSProjector k j) (𝟙 _)).backward
          ((diagrams.referencePair cylinders (symmetricLaws.integralSectorDimensions sectors) r).backward
            q)) := by
  rw [← (A.adjointPair j o r).adjoint, A.adjointPair_forward_factor k j o r p,
    (diagrams.referencePair cylinders (symmetricLaws.integralSectorDimensions sectors) r).adjoint,
    (A.adjointPair j (symmetricLaws.prodHSProjector k j) (𝟙 _)).adjoint]

/-- The universal forward operation commutes with reference change,
with the reference map tensored by the identity of the letter. -/
theorem adjointPair_forward_reference (f : J ⟶ O) (p : diagrams.KernelIndex J) :
    (A.adjointPair o (symmetricLaws.prodHSProjector k o) (𝟙 _)).forward
        ((diagrams.referencePair cylinders (symmetricLaws.integralSectorDimensions sectors) f).forward p) =
      (diagrams.referencePair cylinders (symmetricLaws.integralSectorDimensions sectors)
        (symmetricLaws.tensorMap (𝟙 K) f)).forward
        ((A.adjointPair j (symmetricLaws.prodHSProjector k j) (𝟙 _)).forward p) := by
  have h := A.natural j (symmetricLaws.prodHSProjector k j) o (symmetricLaws.prodHSProjector k o) (𝟙 _) (𝟙 _)
    (imageDagger partitionFunction traceFolds f) (imageDagger partitionFunction traceFolds
      (symmetricLaws.tensorMap (𝟙 K) f)) (by
      simp only [imageDagger_invol, Category.comp_id, Category.id_comp]) p.label p.morphism
  change (⟨A.withFactor p.label,
      A.insertHom o (symmetricLaws.prodHSProjector k o) (𝟙 _) p.label (imageDagger partitionFunction traceFolds
        f ≫ p.morphism),
      A.insertVector p.label p.vector⟩ : diagrams.KernelIndex (symmetricLaws.prod K O)) =
    ⟨A.withFactor p.label, imageDagger partitionFunction traceFolds (symmetricLaws.tensorMap (𝟙 K) f) ≫
      A.insertHom j (symmetricLaws.prodHSProjector k j) (𝟙 _) p.label p.morphism,
        A.insertVector p.label p.vector⟩
  rw [h]

end TensorInsertion
end Wormholes.TracePairingData.MorphismDiagrams
