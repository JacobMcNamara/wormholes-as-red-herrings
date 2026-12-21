module

public import Wormholes.MorphismKernel

/-!
# Adjointness of insertion of a tensor factor and its dual

The identity for the two evaluations (`eval_insertDual`) and the
corresponding matrix element identity give adjointness with respect
to the kernel on the two sets of indices.
-/

@[expose] public noncomputable section

open CategoryTheory Matrix
open scoped Classical

namespace Wormholes.TracePairingData.MorphismDiagrams.TensorInsertion

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {partitionFunction :
    PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} {κ : Type*} {Y : κ → ProjectorImage bordisms partitionFunction traceFolds}
  {B : κ → Type*} [∀ a, Fintype (B a)] {y : ∀ a, (Y a).HSProjector}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets} {symmetricLaws :
    boundaryOps.SymmetricLaws}
  {sectors : SectorRepresentatives bordisms partitionFunction traceFolds}
    {K : ProjectorImage bordisms partitionFunction traceFolds} {diagrams : MorphismDiagrams Y B y}
  (A : TensorInsertion symmetricLaws sectors K diagrams)
  {J O : ProjectorImage bordisms partitionFunction traceFolds} (j : J.HSProjector) (o : O.HSProjector)
  (r : symmetricLaws.prod K J ⟶ O)

attribute [local irreducible] MorphismDiagrams.eval

private theorem intrinsic_adjoint (T : ∀ a, sectors.Resolution (Y a))
    (a b : κ) (f : J ⟶ Y a) (g : O ⟶ Y b) (p : B a → ℂ) (q : B b → ℂ) :
    star (A.insertVector a p) ⬝ᵥ
        (diagrams.eval cylinders (symmetricLaws.integralSectorDimensions sectors) T (A.withFactor a) b
          (imageDagger partitionFunction traceFolds g ≫ A.insertHom j o r a f)).mulVec q =
      star p ⬝ᵥ
        (diagrams.eval cylinders (symmetricLaws.integralSectorDimensions sectors) T a (A.withDual b)
          (imageDagger partitionFunction traceFolds (A.insertDualHom j o r b g) ≫
            f)).mulVec (A.insertDualVector b q) := by
  rw [← A.eval_insertDual T j o r a b f g]
  exact A.matrixElement a b _ p q

/-- The two state operations of a letter action are an adjoint pair. -/
def adjointPair : diagrams.AdjointPair cylinders (symmetricLaws.integralSectorDimensions sectors) J O where
  forward p :=
    { label := A.withFactor p.label
      morphism := A.insertHom j o r p.label p.morphism
      vector := A.insertVector p.label p.vector }
  backward q :=
    { label := A.withDual q.label
      morphism := A.insertDualHom j o r q.label q.morphism
      vector := A.insertDualVector q.label q.vector }
  adjoint := by
    rintro T ⟨a, f, p⟩ ⟨b, g, q⟩
    exact intrinsic_adjoint A j o r T a b f g p q

@[simp]
theorem adjointPair_forward_label (p : diagrams.KernelIndex J) :
    ((A.adjointPair j o r).forward p).label = A.withFactor p.label := rfl

@[simp]
theorem adjointPair_forward_morphism (p : diagrams.KernelIndex J) :
    ((A.adjointPair j o r).forward p).morphism = A.insertHom j o r p.label p.morphism := rfl

@[simp]
theorem adjointPair_forward_vector (p : diagrams.KernelIndex J) :
    ((A.adjointPair j o r).forward p).vector = A.insertVector p.label p.vector := rfl

@[simp]
theorem adjointPair_backward_label (q : diagrams.KernelIndex O) :
    ((A.adjointPair j o r).backward q).label = A.withDual q.label := rfl

@[simp]
theorem adjointPair_backward_morphism (q : diagrams.KernelIndex O) :
    ((A.adjointPair j o r).backward q).morphism = A.insertDualHom j o r q.label q.morphism := rfl

@[simp]
theorem adjointPair_backward_vector (q : diagrams.KernelIndex O) :
    ((A.adjointPair j o r).backward q).vector = A.insertDualVector q.label q.vector := rfl

end Wormholes.TracePairingData.MorphismDiagrams.TensorInsertion
