module

public import Wormholes.BlockClosure
public import Wormholes.BlockOperations

/-!
# A comparison on every pair of positive and dual blocks

The labels of the two factors vary independently. No upper bound
on the number of available blocks is required.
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

namespace BlockFront

variable {symmetricLaws} {M : BlockRows x E symmetricLaws v B} {s : κ → κ → ℂ}
  (A : BlockFront symmetricLaws v B M s)
  (h : BlockLaws symmetricLaws v s)


open BlockRows
include A h in
theorem mixed_comp {a b c : κ} {i j l : ι}
    (p) (q) (hp : p ∈ mixed symmetricLaws v B M s c b i l) (hq : q ∈ mixed symmetricLaws v B M s a c l j) :
    (p.1 * q.1,q.2 ≫ p.2) ∈ mixed symmetricLaws v B M s a b i j := by
  obtain ⟨p,hp,rfl⟩ := hp
  obtain ⟨q,hq,rfl⟩ := hq
  refine ⟨_, A.triple_mem h q _ hq (M.dagger p hp), Prod.ext ?_ ?_⟩
  · let r := matrixBiInside (matrixBiCrossed q.1 p.1ᴴ)
    change s a b • matrixPartialTransposeBetween (E j) (E i) (B a) (B b)
        ((s c a * s c b) • s a b • r) =
      (s c b • matrixPartialTransposeBetween (E l) (E i) (B c) (B b) p.1) *
        (s a c • matrixPartialTransposeBetween (E j) (E l) (B a) (B c) q.1)
    change s a b • (s c a * s c b) • s a b •
      matrixPartialTransposeBetween (E j) (E i) (B a) (B b) r = _
    rw [smul_comm (s a b) (s c a * s c b), smul_smul (s a b) (s a b),
      h.mul_self, one_smul]
    unfold r
    rw [matrixPartialTransposeBetween_product, ← matrixPartialTransposeBetween_dagger,
      Matrix.conjTranspose_conjTranspose,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, h.symm a c, mul_comm (s c b)]
  · have he := symmetricLaws.partialTransposeBetween_product (x j) (x i) (v a) (v b) (x l) (v c)
      (h.dualityTensor a c) (h.dualityTensor b c) (h.dualityTensor b a) (h.square a b c)
      (imageDagger partitionFunction traceFolds q.2) p.2
    rw [imageDagger_invol, h.dagger a c (x j) (x l), imageDagger_invol] at he
    exact he

def mixedDiagrams (A : BlockFront symmetricLaws v B M s) (h : BlockLaws symmetricLaws v s) :
    MorphismDiagrams (fun d : κ × ι => symmetricLaws.prod (X d.2) (symmetricLaws.dualObj (v d.1)))
      (fun d => E d.2 × B d.1) (fun d => symmetricLaws.prodHSProjector (x d.2) (symmetricLaws.dualHSProjector
        (v d.1))) where
  hom i j := mixed symmetricLaws v B M s j.1 i.1 i.2 j.2
  identity := by
    intro i
    convert mixed_id B M h i.1 i.2 using 1
    congr!
  dagger := fun p hp => mixed_dagger B M h p hp
  comp := fun p q hp hq => A.mixed_comp h p q hp hq
  gram := fun i j => mixed_gram B M h j.1 i.1 i.2 j.2

theorem mixedDiagrams_mem (a b : κ) (i j : ι) (p) :
    p ∈ (A.mixedDiagrams h).hom (b,i) (a,j) ↔
      ∃ q ∈ M.hom (a,i) (b,j), (s a b • matrixPartialTransposeBetween (E j) (E i) (B a) (B b) q.1,
        symmetricLaws.partialTransposeBetween (x j) (x i) (v a) (v b) q.2) = p := Iff.rfl

end BlockFront
end MorphismDiagrams
end Wormholes.TracePairingData
