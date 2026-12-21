module

public import Wormholes.CrossClosure
public import Wormholes.CrossOperations

/-!
# A full comparison on objects with a trailing dual

Composition follows by a swap between the two positive diagrams and
a partial trace. The space obtained is the exact image of the whole
positive space with one additional factor.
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

include A h

theorem partialTransposeDiagrams_comp {i j k}
    (a : MatrixMorphismPair (symmetricLaws.prod (X j) (symmetricLaws.dualObj v)) (symmetricLaws.prod (X i)
      (symmetricLaws.dualObj v))
      (E j × B) (E i × B))
    (b : MatrixMorphismPair (symmetricLaws.prod (X k) (symmetricLaws.dualObj v)) (symmetricLaws.prod (X j)
      (symmetricLaws.dualObj v))
      (E k × B) (E j × B))
    (ha : a ∈ Front.crossing symmetricLaws v B M e i j) (hb : b ∈ Front.crossing symmetricLaws v B M e j k) :
    (a.1 * b.1,b.2 ≫ a.2) ∈ Front.crossing symmetricLaws v B M e i k := by
  obtain ⟨p,hp,rfl⟩ := ha
  obtain ⟨q,hq,rfl⟩ := hb
  refine ⟨_,A.triple_mem h q _ hq (M.dagger p hp),Prod.ext ?_ ?_⟩
  · change e • matrixPartialTranspose (E k) (E i) B (e • matrixInside (matrixCrossed q.1 p.1ᴴ)) =
      (e • matrixPartialTranspose (E j) (E i) B p.1) * (e • matrixPartialTranspose (E k) (E j) B q.1)
    have hc (m : Matrix (B × E i) (B × E k) ℂ) :
        matrixPartialTranspose (E k) (E i) B (e • m) = e • matrixPartialTranspose (E k) (E i) B m := rfl
    rw [hc, matrixPartialTranspose_product, ← matrixPartialTranspose_dagger,
      Matrix.conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul]
  · have he := symmetricLaws.partialTranspose_product (x k) (x i) v (x j) h.dualityTensor h.square
      (imageDagger partitionFunction traceFolds q.2) p.2
    rw [imageDagger_invol,
      symmetricLaws.partialTranspose_dagger (x k) (x j) v h.trace h.invol h.dualityTensor h.square h.real
        h.nonzero,
      imageDagger_invol] at he
    exact he

def partialTransposeDiagrams (A : DoubleFront symmetricLaws v B M e) (h : CrossingLaws symmetricLaws v e) :
    MorphismDiagrams (fun i => symmetricLaws.prod (X i) (symmetricLaws.dualObj v)) (fun i => E i × B)
    (fun i => symmetricLaws.prodHSProjector (x i) (symmetricLaws.dualHSProjector v)) where
  hom := Front.crossing symmetricLaws v B M e
  identity := by
    intro i
    convert partialTransposeDiagrams_id (M := M) h i using 1
    congr!
  dagger := fun p hp => partialTransposeDiagrams_dagger h p hp
  comp := fun a b ha hb => A.partialTransposeDiagrams_comp h a b ha hb
  gram := Front.crossing_gram B M h


end DoubleFront
end MorphismDiagrams
end Wormholes.TracePairingData
