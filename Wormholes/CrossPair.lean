module

public import Wormholes.DoubleFront

/-!
# Partial transpose on pairs of matrices and morphisms

The matrix coordinate receives one parity factor. It cancels from the
Gram pairing. Identity and adjoint are transported by the same map.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} {A B C : Obj}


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

variable (M : Front x E symmetricLaws v B) (e : ℂ)

namespace Front

variable (x E) in
def crossPair (i j : ι) :
    MatrixMorphismPair (symmetricLaws.prod V (X j)) (symmetricLaws.prod V (X i)) (B × E j) (B × E i) →ₗ[ℂ]
      MatrixMorphismPair (symmetricLaws.prod (X j) (symmetricLaws.dualObj v)) (symmetricLaws.prod (X i)
        (symmetricLaws.dualObj v)) (E j × B) (E i × B) where
  toFun p := (e • matrixPartialTranspose (E j) (E i) B p.1, symmetricLaws.partialTranspose (x j) (x i) v p.2)
  map_add' p q := by
    apply Prod.ext
    · exact smul_add _ (matrixPartialTranspose (E j) (E i) B p.1) (matrixPartialTranspose (E j) (E i) B q.1)
    · exact symmetricLaws.partialTranspose_add _ _ _ _ _
  map_smul' c p := by
    apply Prod.ext
    · exact smul_comm e c (matrixPartialTranspose (E j) (E i) B p.1)
    · exact symmetricLaws.partialTranspose_smul _ _ _ _ _

def crossing (i j : ι) := (M.hom i j).map (crossPair E x symmetricLaws v B e i j)

variable {symmetricLaws v e} (h : CrossingLaws symmetricLaws v e)
include h

theorem crossing_gram (i j : ι) :
    GramMatch (symmetricLaws.prodHSProjector (x j) (symmetricLaws.dualHSProjector v))
      (Y := symmetricLaws.prod (X i) (symmetricLaws.dualObj v)) (I := E j × B) (J := E i × B)
      (crossing symmetricLaws v B M e i j : Set _) := by
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
  change ((e • matrixPartialTranspose (E j) (E i) B p.1)ᴴ * (e • matrixPartialTranspose (E j)
    (E i) B q.1)).trace =
    inner ℂ ((symmetricLaws.prodHSProjector (x j) (symmetricLaws.dualHSProjector v)).outKet (symmetricLaws.partialTranspose (x j) (x i) v p.2))
      ((symmetricLaws.prodHSProjector (x j) (symmetricLaws.dualHSProjector v)).outKet (symmetricLaws.partialTranspose (x j) (x i) v q.2))
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    h.real, h.mul_self, one_smul, matrixPartialTranspose_pairing, symmetricLaws.partialTranspose_inner]
  exact M.gram i j p hp q hq

end Front
end MorphismDiagrams
end Wormholes.TracePairingData
