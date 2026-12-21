module

public import Wormholes.CrossPair

/-!
# Identity and dagger in the transported spaces

Both coordinates have the same parity scalar at the identity.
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
  {boundaryOps : BoundaryOps kets} {ι : Type*} {X : ι → ProjectorImage bordisms partitionFunction traceFolds}
  {E : ι → Type u} [∀ i, Fintype (E i)] {x : ∀ i, (X i).HSProjector}
  {V : ProjectorImage bordisms partitionFunction traceFolds}
  (diagrams : MorphismDiagrams X E x) (symmetricLaws : boundaryOps.SymmetricLaws) (v : V.HSProjector)
    (B : Type u) [Fintype B]

namespace DoubleFront

variable {symmetricLaws v B} {M : Front x E symmetricLaws v B} {e : ℂ} (A : DoubleFront symmetricLaws v B M e)
  (h : CrossingLaws symmetricLaws v e)

include h

theorem partialTransposeDiagrams_id (i : ι) :
    ((1, 𝟙 (symmetricLaws.prod (X i) (symmetricLaws.dualObj v))) :
      MatrixMorphismPair (symmetricLaws.prod (X i) (symmetricLaws.dualObj v)) (symmetricLaws.prod (X i)
        (symmetricLaws.dualObj v))
        (E i × B) (E i × B)) ∈ Front.crossing symmetricLaws v B M e i i := by
  have h1 : matrixPartialTranspose (E i) (E i) B 1 = 1 := by
    ext ⟨a,b⟩ ⟨c,d⟩
    simp [matrixPartialTranspose_apply, Matrix.one_apply, and_comm, eq_comm]
  have hy : Front.crossPair E x symmetricLaws v B e i i (1,𝟙 _) ∈ Front.crossing symmetricLaws v B M e i i :=
    by
      refine ⟨_,M.identity i,congrArg (Front.crossPair E x symmetricLaws v B e i i) (Prod.ext ?_ rfl)⟩
      ext a b
      by_cases hab : a = b <;> simp [Matrix.one_apply,hab]
  have hp := (Front.crossing symmetricLaws v B M e i i).smul_mem e hy
  change e • (e • matrixPartialTranspose (E i) (E i) B 1,
    symmetricLaws.partialTranspose (x i) (x i) v (𝟙 _)) ∈ Front.crossing symmetricLaws v B M e i i at hp
  rw [h1, symmetricLaws.partialTranspose_id (x i) v h.trace h.dualityTensor h.square h.real, Prod.smul_mk,
    smul_smul, smul_smul, h.mul_self, one_smul, one_smul] at hp
  exact hp

theorem partialTransposeDiagrams_dagger {i j}
    (p : MatrixMorphismPair (symmetricLaws.prod (X j) (symmetricLaws.dualObj v)) (symmetricLaws.prod (X i)
      (symmetricLaws.dualObj v))
      (E j × B) (E i × B)) (hp : p ∈ Front.crossing symmetricLaws v B M e i j) :
    (p.1ᴴ, imageDagger partitionFunction traceFolds p.2) ∈ Front.crossing symmetricLaws v B M e j i := by
  obtain ⟨a,ha,rfl⟩ := hp
  refine ⟨_, M.dagger a ha, Prod.ext ?_ ?_⟩
  · change e • matrixPartialTranspose (E i) (E j) B a.1ᴴ = (e • matrixPartialTranspose (E j) (E i) B a.1)ᴴ
    rw [Matrix.conjTranspose_smul, matrixPartialTranspose_dagger, h.real]
  · exact symmetricLaws.partialTranspose_dagger (x j) (x i) v h.trace h.invol h.dualityTensor h.square h.real
      h.nonzero _


end DoubleFront
end MorphismDiagrams
end Wormholes.TracePairingData
