module

public import Wormholes.BlockCross

/-!
# Identity and adjoint for diagrams on mixed blocks
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds}


open CategoryTheory
open scoped Classical

open Matrix


universe u


open scoped Kronecker

namespace MorphismDiagrams

variable {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders :
  bordisms.CylinderSemigroup} {kets : KetBordisms spatial disjointUnion cylinders}
  {boundaryOps : BoundaryOps kets} {ι κ : Type*} {X : ι → ProjectorImage bordisms partitionFunction traceFolds}
  {E : ι → Type u} [∀ i, Fintype (E i)] {x : ∀ i, (X i).HSProjector}
  (symmetricLaws : boundaryOps.SymmetricLaws) {V : κ → ProjectorImage bordisms partitionFunction traceFolds}
  {v : ∀ a, (V a).HSProjector} {B : κ → Type u} [∀ a, Fintype (B a)]

variable (v B)
  (M : BlockRows x E symmetricLaws v B) (s : κ → κ → ℂ)

namespace BlockRows


variable {symmetricLaws v s} (h : BlockLaws symmetricLaws v s)
include h

theorem mixed_id (a : κ) (i : ι) :
    ((1, 𝟙 (symmetricLaws.prod (X i) (symmetricLaws.dualObj (v a)))) :
      MatrixMorphismPair (symmetricLaws.prod (X i) (symmetricLaws.dualObj (v a))) (symmetricLaws.prod (X i)
        (symmetricLaws.dualObj (v a)))
        (E i × B a) (E i × B a)) ∈ mixed symmetricLaws v B M s a a i i := by
  have h1 : matrixPartialTransposeBetween (E i) (E i) (B a) (B a) 1 = 1 := by
    ext ⟨j,b⟩ ⟨k,c⟩
    simp [Matrix.one_apply, and_comm, eq_comm]
  have hy : move E x symmetricLaws v B s a a i i (1,𝟙 _) ∈ mixed symmetricLaws v B M s a a i i := by
    refine ⟨_,M.identity (a,i),congrArg (move E x symmetricLaws v B s a a i i) (Prod.ext ?_ rfl)⟩
    ext p q
    by_cases hpq : p = q <;> simp [Matrix.one_apply,hpq]
  have hp := (mixed symmetricLaws v B M s a a i i).smul_mem (s a a) hy
  change s a a • (s a a • matrixPartialTransposeBetween (E i) (E i) (B a) (B a) 1,
    symmetricLaws.partialTranspose (x i) (x i) (v a) (𝟙 _)) ∈ mixed symmetricLaws v B M s a a i i at hp
  have ha := h.diagonal a
  rw [h1, symmetricLaws.partialTranspose_id (x i) (v a) ha.trace ha.dualityTensor ha.square ha.real,
    Prod.smul_mk,
    smul_smul, smul_smul, h.mul_self, one_smul, one_smul] at hp
  exact hp

theorem mixed_dagger {a b : κ} {i j : ι} (p) (hp : p ∈ mixed symmetricLaws v B M s a b i j) :
    (p.1ᴴ, imageDagger partitionFunction traceFolds p.2) ∈ mixed symmetricLaws v B M s b a j i := by
  obtain ⟨q,hq,rfl⟩ := hp
  refine ⟨_,M.dagger q hq,Prod.ext ?_ ?_⟩
  · change s b a • matrixPartialTransposeBetween (E i) (E j) (B b) (B a) q.1ᴴ =
      (s a b • matrixPartialTransposeBetween (E j) (E i) (B a) (B b) q.1)ᴴ
    rw [Matrix.conjTranspose_smul, matrixPartialTransposeBetween_dagger, h.real, h.symm a b]
  · exact h.dagger a b (x j) (x i) _

end BlockRows
end MorphismDiagrams
end Wormholes.TracePairingData
