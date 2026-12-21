module

public import Wormholes.TensorSpace
public import Wormholes.TensorSlice

/-!
# Matrix slices separate the product diagram space
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds}


open CategoryTheory Matrix
open scoped Kronecker Classical ComplexOrder

namespace MorphismDiagrams
variable {boundaryOps : BoundaryOps kets} {ι κ : Type*}
  {X : ι → ProjectorImage bordisms partitionFunction traceFolds} {Y : κ →
    ProjectorImage bordisms partitionFunction traceFolds}
  {E : ι → Type*} {B : κ → Type*} [∀ i, Fintype (E i)] [∀ j, Fintype (B j)]
  {x : ∀ i, (X i).HSProjector} {y : ∀ j, (Y j).HSProjector}
  (diagrams₁ : MorphismDiagrams X E x) (symmetricLaws : boundaryOps.SymmetricLaws) (diagrams₂ :
    MorphismDiagrams Y B y)

variable {i j : ι} {k l : κ} {M N : Matrix (E i × B k) (E j × B l) ℂ}

/-- Even a matrix outside the spectator diagram space defines a slice
landing in the second diagram space. -/
theorem tensor_slice_mem (a : Matrix (E i) (E j) ℂ)
    (hm : M ∈ (diagrams₁.tensor symmetricLaws diagrams₂).matrixSpace (i,k) (j,l)) :
    matrixSlice a M ∈ diagrams₂.matrixSpace k l := by
  refine diagrams₁.tensor_induction symmetricLaws diagrams₂ hm
    (p := fun m => matrixSlice a m ∈ diagrams₂.matrixSpace k l) ?_ ?_ ?_ ?_
  · intro u _ v hv
    rw [matrixSlice_tensor]
    exact (diagrams₂.matrixSpace k l).smul_mem _ hv
  · rw [map_zero]
    exact (diagrams₂.matrixSpace k l).zero_mem
  · intro u v hu hv
    rw [map_add]
    exact (diagrams₂.matrixSpace k l).add_mem hu hv
  · intro c u hu
    rw [map_smul]
    exact (diagrams₂.matrixSpace k l).smul_mem _ hu

theorem tensor_ext (hm : M ∈ (diagrams₁.tensor symmetricLaws diagrams₂).matrixSpace (i,k) (j,l))
    (hn : N ∈ (diagrams₁.tensor symmetricLaws diagrams₂).matrixSpace (i,k) (j,l))
    (h : ∀ a ∈ diagrams₁.hom i j, matrixSlice a.1 M = matrixSlice a.1 N) :
    M = N := by
  rw [← sub_eq_zero, ← Matrix.trace_conjTranspose_mul_self_eq_zero_iff]
  refine diagrams₁.tensor_induction symmetricLaws diagrams₂ ((diagrams₁.tensor symmetricLaws
    diagrams₂).matrixSpace (i,k) (j,l) |>.sub_mem hm hn)
    (p := fun u => (uᴴ * (M-N)).trace = 0) ?_ ?_ ?_ ?_
  · intro a ha b _
    obtain ⟨g,hg⟩ := (diagrams₁.mem_matrixSpace _ _ _).mp ha
    have he : matrixSlice a M = matrixSlice a N := h (a,g) hg
    rw [matrixSlice_pairing, map_sub, he, sub_self, Matrix.mul_zero, Matrix.trace_zero]
  · simp
  · intro u v hu hv
    rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add, hu, hv, add_zero]
  · intro c u hu
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul, hu, smul_zero]


end MorphismDiagrams
end Wormholes.TracePairingData
