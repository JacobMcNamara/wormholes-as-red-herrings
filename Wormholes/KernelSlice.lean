module

public import Wormholes.TensorExt

/-!
# A single diagram extracting a prescribed matrix block

Trace duality on the external matrix space represents any coordinate
functional by a diagram. The same diagram extracts that coordinate from
all tensor products, for arbitrary internal labels.
-/

@[expose] public noncomputable section
open Matrix
open scoped Kronecker Classical ComplexOrder

namespace Wormholes.TracePairingData.MorphismDiagrams

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} {ι κ : Type*}
  {X : ι → ProjectorImage bordisms partitionFunction traceFolds} {Y : κ →
    ProjectorImage bordisms partitionFunction traceFolds}
  {E : ι → Type*} {B : κ → Type*} [∀ i, Fintype (E i)] [∀ j, Fintype (B j)]
  {x : ∀ i, (X i).HSProjector} {y : ∀ j, (Y j).HSProjector}
  (diagrams₁ : MorphismDiagrams X E x) (symmetricLaws : boundaryOps.SymmetricLaws) (diagrams₂ :
    MorphismDiagrams Y B y)
  (i j : ι)

private def matrixTraceDual :
    ↥(diagrams₁.matrixSpace i j) →ₗ[ℂ] Module.Dual ℂ ↥(diagrams₁.matrixSpace j i) where
  toFun A :=
    { toFun M := (A.val * M.val).trace
      map_add' M N := by simp [Matrix.mul_add]
      map_smul' c M := by simp }
  map_add' A A' := by ext M; simp [Matrix.add_mul]
  map_smul' c A := by ext M; simp

private theorem matrixTraceDual_injective : Function.Injective (diagrams₁.matrixTraceDual i j) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro A hA
  obtain ⟨f, hf⟩ := (diagrams₁.mem_matrixSpace i j _).mp A.property
  have hadj : A.valᴴ ∈ diagrams₁.matrixSpace j i := diagrams₁.fst_mem _ (diagrams₁.dagger (A.val,f) hf)
  have he := DFunLike.congr_fun hA ⟨A.valᴴ, hadj⟩
  change (A.val * A.valᴴ).trace = 0 at he
  rw [Matrix.trace_mul_comm, Matrix.trace_conjTranspose_mul_self_eq_zero_iff] at he
  exact Subtype.ext he

private theorem matrixSpace_finrank_le :
    Module.finrank ℂ ↥(diagrams₁.matrixSpace i j) ≤ Module.finrank ℂ ↥(diagrams₁.matrixSpace j i) := by
  have h := LinearMap.finrank_le_finrank_of_injective (diagrams₁.matrixTraceDual_injective i j)
  rwa [Subspace.dual_finrank_eq] at h

/-- A diagram represents the coordinate functional on its external matrix space. -/
theorem exists_entry_pairing (u : E i) (v : E j) :
    ∃ z ∈ diagrams₁.hom i j, ∀ A ∈ diagrams₁.matrixSpace i j, (z.1ᴴ * A).trace = A u v := by
  have hdim : Module.finrank ℂ ↥(diagrams₁.matrixSpace j i) =
      Module.finrank ℂ (Module.Dual ℂ ↥(diagrams₁.matrixSpace i j)) := by
    rw [Subspace.dual_finrank_eq]
    exact le_antisymm (diagrams₁.matrixSpace_finrank_le j i) (diagrams₁.matrixSpace_finrank_le i j)
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp
    (diagrams₁.matrixTraceDual_injective j i)
  let φ : Module.Dual ℂ ↥(diagrams₁.matrixSpace i j) :=
    { toFun := fun A => A.val u v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨M, hM⟩ := hs φ
  obtain ⟨f, hf⟩ := (diagrams₁.mem_matrixSpace j i _).mp M.property
  refine ⟨_, diagrams₁.dagger (M.val, f) hf, ?_⟩
  intro A hA
  change (M.valᴴᴴ * A).trace = A u v
  rw [Matrix.conjTranspose_conjTranspose]
  exact DFunLike.congr_fun hM ⟨A, hA⟩

/-- The representing diagram can be chosen before both internal labels
and the matrix to be sliced. -/
theorem exists_entry_slice (u : E i) (v : E j) :
    ∃ z ∈ diagrams₁.hom i j, ∀ (a b : κ) (M : Matrix (E i × B a) (E j × B b) ℂ),
      M ∈ (diagrams₁.tensor symmetricLaws diagrams₂).matrixSpace (i,a) (j,b) →
        matrixSlice z.1 M = M.submatrix (fun x => (u,x)) (fun y => (v,y)) := by
  obtain ⟨z, hz, ht⟩ := diagrams₁.exists_entry_pairing i j u v
  refine ⟨z, hz, ?_⟩
  intro a b M hM
  refine diagrams₁.tensor_induction symmetricLaws diagrams₂ hM
    (p := fun N => matrixSlice z.1 N = N.submatrix (fun x => (u,x)) (fun y => (v,y)))
    ?_ ?_ ?_ ?_
  · intro A hA N _
    rw [matrixSlice_tensor, ht A hA]
    rfl
  · rw [map_zero]; rfl
  · intro A N hA hN
    rw [map_add, hA, hN]
    rfl
  · intro c N hN
    rw [map_smul, hN]
    rfl

end Wormholes.TracePairingData.MorphismDiagrams
