module

public import Wormholes.MorphismTensor
public import Wormholes.MorphismRange

/-!
# The matrix image of a product of two diagram systems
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

/-- The subspace of first coordinates of a diagram space. -/
def matrixSpace (i j : ι) : Submodule ℂ (Matrix (E i) (E j) ℂ) :=
  (diagrams₁.hom i j).map (LinearMap.fst ℂ _ _)

theorem mem_matrixSpace (i j : ι) (M : Matrix (E i) (E j) ℂ) :
    M ∈ diagrams₁.matrixSpace i j ↔ ∃ g, (M,g) ∈ diagrams₁.hom i j := by
  constructor
  · rintro ⟨⟨m,g⟩,hg,h⟩
    change m = M at h
    exact ⟨g,h ▸ hg⟩
  · rintro ⟨g,hg⟩
    exact ⟨(M,g),hg,rfl⟩

theorem fst_mem {i j : ι} (p) (hp : p ∈ diagrams₁.hom i j) : p.1 ∈ diagrams₁.matrixSpace i j :=
  ⟨p,hp,rfl⟩

theorem eval_mem (cylinders : bordisms.CylinderSemigroup) {sectors : SectorRepresentatives bordisms
    partitionFunction traceFolds} (hi : sectors.IntegralSectorDimensions cylinders)
    (T : ∀ i, sectors.Resolution (X i)) (i j : ι) (f : X j ⟶ X i) :
    diagrams₁.eval cylinders hi T i j f ∈ diagrams₁.matrixSpace i j :=
  (diagrams₁.mem_matrixSpace i j _).mpr (diagrams₁.evaluates cylinders hi T i j f).1

variable {i j : ι} {k l : κ}

theorem kronecker_mem {A : Matrix (E i) (E j) ℂ} {M : Matrix (B k) (B l) ℂ}
    (ha : A ∈ diagrams₁.matrixSpace i j) (hm : M ∈ diagrams₂.matrixSpace k l) :
    A ⊗ₖ M ∈ (diagrams₁.tensor symmetricLaws diagrams₂).matrixSpace (i,k) (j,l) := by
  obtain ⟨f,hf⟩ := (diagrams₁.mem_matrixSpace _ _ _).mp ha
  obtain ⟨g,hg⟩ := (diagrams₂.mem_matrixSpace _ _ _).mp hm
  exact (diagrams₁.tensor symmetricLaws diagrams₂).fst_mem _ (diagrams₁.tensor_mem symmetricLaws diagrams₂
    (i := (i,k)) (j := (j,l)) _ _ hf hg)

/-- Prove a property of matrix coordinates by checking elementary
tensors and linear combinations, irrespective of the arrow coordinates. -/
theorem tensor_induction {M : Matrix (E i × B k) (E j × B l) ℂ}
    (hm : M ∈ (diagrams₁.tensor symmetricLaws diagrams₂).matrixSpace (i,k) (j,l))
    {p : Matrix (E i × B k) (E j × B l) ℂ → Prop}
    (pair : ∀ A ∈ diagrams₁.matrixSpace i j, ∀ B ∈ diagrams₂.matrixSpace k l, p (A ⊗ₖ B))
    (zero : p 0) (add : ∀ a b, p a → p b → p (a + b)) (smul : ∀ (c : ℂ) a, p a → p (c • a)) :
    p M := by
  obtain ⟨f,hf⟩ := ((diagrams₁.tensor symmetricLaws diagrams₂).mem_matrixSpace _ _ _).mp hm
  have h : ∀ q ∈ (diagrams₁.tensor symmetricLaws diagrams₂).hom (i,k) (j,l), p q.1 := by
    intro q hq
    rw [tensor_hom] at hq
    induction hq using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨a,ha,b,hb,rfl⟩ := ha
      exact pair _ (diagrams₁.fst_mem _ ha) _ (diagrams₂.fst_mem _ hb)
    | zero => exact zero
    | add a b _ _ ha hb => exact add _ _ ha hb
    | smul c a _ ha => exact smul c _ ha
  exact h _ hf

end MorphismDiagrams
end Wormholes.TracePairingData
