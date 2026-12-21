module

public import Wormholes.CrossPair

/-!
# Crossed compositions in a positive diagram system

Closing the middle position of a double positive diagram first
exchanges adjacent factors on both sides. The two signs cancel.
The crossing between a pair of amplified maps has one sign.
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

include h in
theorem swap_inv (i : ι) :
    (e • matrixHeadSwap B B (E i), (symmetricLaws.headSwap v v (x i)).inv) ∈ A.system.hom i i := by
  rw [h.invol (x i)]
  exact A.swap i

include A h

theorem inside_mem {i j}
    (p : MatrixMorphismPair (symmetricLaws.prod V (symmetricLaws.prod V (X j)))
      (symmetricLaws.prod V (symmetricLaws.prod V (X i)))
      (B × (B × E j)) (B × (B × E i))) (hp : p ∈ A.system.hom i j) :
    (matrixInside p.1,symmetricLaws.closeInside (x j) (x i) v v p.2) ∈ M.hom i j := by
  have h₁ := A.system.comp p _ hp (A.swap j)
  have h₂ := A.system.comp _ _ (A.swap_inv h i) h₁
  change (e • matrixHeadSwap B B (E i) * (p.1 * (e • matrixHeadSwap B B (E j))),
    ((symmetricLaws.headSwap v v (x j)).hom ≫ p.2) ≫ (symmetricLaws.headSwap v v (x i)).inv) ∈ A.system.hom
      i j at h₂
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, smul_smul, h.mul_self,
    one_smul, ← Matrix.mul_assoc, Category.assoc] at h₂
  exact A.close _ h₂

theorem crossed_mem {i j k}
    (p : MatrixMorphismPair (symmetricLaws.prod V (X j)) (symmetricLaws.prod V (X k)) (B × E j) (B × E k))
    (q : MatrixMorphismPair (symmetricLaws.prod V (X i)) (symmetricLaws.prod V (X k)) (B × E i) (B × E k))
    (hp : p ∈ M.hom k j) (hq : q ∈ M.hom k i) :
    (e • matrixCrossed p.1 q.1,symmetricLaws.crossed v (x k) p.2 q.2) ∈ A.system.hom i j := by
  have h₁ := A.system.comp _ _ (A.pad _ (M.dagger q hq)) (A.swap_inv h k)
  have h₂ := A.system.comp _ _ h₁ (A.pad p hp)
  change ((((1 : Matrix B B ℂ) ⊗ₖ q.1ᴴ) * (e • matrixHeadSwap B B (E k))) *
      ((1 : Matrix B B ℂ) ⊗ₖ p.1), symmetricLaws.crossed v (x k) p.2 q.2) ∈ A.system.hom i j at h₂
  rw [Matrix.mul_smul, Matrix.smul_mul] at h₂
  exact h₂

theorem triple_mem {i j k}
    (p : MatrixMorphismPair (symmetricLaws.prod V (X j)) (symmetricLaws.prod V (X k)) (B × E j) (B × E k))
    (q : MatrixMorphismPair (symmetricLaws.prod V (X i)) (symmetricLaws.prod V (X k)) (B × E i) (B × E k))
    (hp : p ∈ M.hom k j) (hq : q ∈ M.hom k i) :
    (e • matrixInside (matrixCrossed p.1 q.1),
      symmetricLaws.closeInside (x j) (x i) v v (symmetricLaws.crossed v (x k) p.2 q.2)) ∈ M.hom i j := by
  have ht := A.inside_mem h _ (A.crossed_mem h p q hp hq)
  simpa only [matrixInside, Matrix.mul_smul, Matrix.smul_mul, map_smul] using ht


end DoubleFront
end MorphismDiagrams
end Wormholes.TracePairingData
