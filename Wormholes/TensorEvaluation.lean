module

public import Wormholes.TensorExt
public import Wormholes.PartialTraceAgainstMorphisms

/-!
# Tensor product evaluation is determined by partial traces
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds}


open CategoryTheory Matrix
open scoped Kronecker Classical

namespace MorphismDiagrams
variable {boundaryOps : BoundaryOps kets} {ι κ : Type*}
  {X : ι → ProjectorImage bordisms partitionFunction traceFolds} {Y : κ →
    ProjectorImage bordisms partitionFunction traceFolds}
  {E : ι → Type*} {B : κ → Type*} [∀ i, Fintype (E i)] [∀ j, Fintype (B j)]
  {x : ∀ i, (X i).HSProjector} {y : ∀ j, (Y j).HSProjector}
  (diagrams₁ : MorphismDiagrams X E x) (symmetricLaws : boundaryOps.SymmetricLaws) (diagrams₂ :
    MorphismDiagrams Y B y)
  {sectors : SectorRepresentatives bordisms partitionFunction traceFolds}
    (hi : sectors.IntegralSectorDimensions cylinders)
  (T : ∀ p : ι × κ, sectors.Resolution (symmetricLaws.prod (X p.1) (Y p.2)))
  (T' : ∀ k, sectors.Resolution (Y k))

variable {i j : ι} {k l : κ}

/-- Test a tensor product evaluation against a single diagram in the
first factor. Resolutions on the product and the second factor can be
chosen independently. -/
theorem matrixSlice_eval (a) (ha : a ∈ diagrams₁.hom i j)
    (f : symmetricLaws.prod (X j) (Y l) ⟶ symmetricLaws.prod (X i) (Y k)) :
    matrixSlice a.1 ((diagrams₁.tensor symmetricLaws diagrams₂).eval cylinders hi T (i,k) (j,l) f) =
      diagrams₂.eval cylinders hi T' k l (symmetricLaws.partialTraceAgainst (y l) (y k) (x j) a.2 f) := by
  apply MatrixMorphismPair.Evaluates.unique _ (diagrams₂.evaluates cylinders hi T' k l _)
  refine ⟨(diagrams₂.mem_matrixSpace k l _).mp
    (diagrams₁.tensor_slice_mem symmetricLaws diagrams₂ a.1 ((diagrams₁.tensor symmetricLaws
      diagrams₂).eval_mem cylinders hi T (i,k) (j,l) f)),?_⟩
  intro b hb
  rw [← matrixSlice_pairing, ← symmetricLaws.partialTraceAgainst_pairing _ _ _ (x i)]
  exact ((diagrams₁.tensor symmetricLaws diagrams₂).evaluates cylinders hi T (i,k)
    (j,l) f).2 (symmetricLaws.tensorPair a b)
    (diagrams₁.tensor_mem symmetricLaws diagrams₂ (i := (i,k)) (j := (j,l)) a b ha hb)

theorem tensor_eval_eq_iff (M : Matrix (E i × B k) (E j × B l) ℂ)
    (hm : M ∈ (diagrams₁.tensor symmetricLaws diagrams₂).matrixSpace (i,k) (j,l))
    (f : symmetricLaws.prod (X j) (Y l) ⟶ symmetricLaws.prod (X i) (Y k)) :
    M = (diagrams₁.tensor symmetricLaws diagrams₂).eval cylinders hi T (i,k) (j,l) f ↔
      ∀ a ∈ diagrams₁.hom i j, matrixSlice a.1 M =
        diagrams₂.eval cylinders hi T' k l (symmetricLaws.partialTraceAgainst (y l) (y k) (x j) a.2 f) := by
  constructor
  · rintro rfl a ha
    exact diagrams₁.matrixSlice_eval symmetricLaws diagrams₂ hi T T' a ha f
  · intro h
    apply diagrams₁.tensor_ext symmetricLaws diagrams₂ hm ((diagrams₁.tensor symmetricLaws diagrams₂).eval_mem
      cylinders hi T _ _ f)
    intro a ha
    exact (h a ha).trans (diagrams₁.matrixSlice_eval symmetricLaws diagrams₂ hi T T' a ha f).symm


end MorphismDiagrams
end Wormholes.TracePairingData
