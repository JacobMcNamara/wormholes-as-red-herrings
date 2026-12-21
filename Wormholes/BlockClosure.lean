module

public import Wormholes.BlockFront

/-!
# A closed crossed product from two rows of positive diagrams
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


include h in
theorem swap_inv (a b : κ) (i : ι) :
    (s a b • matrixHeadSwap (B b) (B a) (E i), (symmetricLaws.headSwap (v a) (v b) (x i)).inv) ∈
      A.system.hom (a,b,i) (b,a,i) := by
  rw [h.inverse, h.symm a b]
  exact A.swap b a i

include h

theorem crossed_mem {a b c : κ} {i j l : ι} (p) (q)
    (hp : p ∈ M.hom (a,l) (c,j)) (hq : q ∈ M.hom (b,l) (c,i)) :
    (s a b • matrixBiCrossed p.1 q.1, symmetricLaws.biCrossed (v a) (v b) (x l) p.2 q.2) ∈
      A.system.hom (a,c,i) (b,c,j) := by
  have ht := A.system.comp _ _ (A.pad a _ (M.dagger q hq)) (A.swap_inv h a b l)
  have hu := A.system.comp _ _ ht (A.pad b p hp)
  change ((((1 : Matrix (B a) (B a) ℂ) ⊗ₖ q.1ᴴ) * (s a b • matrixHeadSwap (B b) (B a) (E l))) *
      ((1 : Matrix (B b) (B b) ℂ) ⊗ₖ p.1), symmetricLaws.biCrossed (v a) (v b) (x l) p.2 q.2) ∈
        A.system.hom (a,c,i) (b,c,j) at hu
  rw [Matrix.mul_smul, Matrix.smul_mul] at hu
  exact hu

include A

theorem inside_mem {a b c : κ} {i j : ι} (p)
    (hp : p ∈ A.system.hom (a,c,i) (b,c,j)) :
    ((s c a * s c b) • matrixBiInside p.1,
      symmetricLaws.biCloseInside (x j) (x i) (v a) (v b) (v c) p.2) ∈ M.hom (a,i) (b,j) := by
  have ht := A.system.comp p _ hp (A.swap c b j)
  have hu := A.system.comp _ _ (A.swap_inv h c a i) ht
  change (s c a • matrixHeadSwap (B a) (B c) (E i) *
    (p.1 * (s c b • matrixHeadSwap (B c) (B b) (E j))),
    ((symmetricLaws.headSwap (v c) (v b) (x j)).hom ≫ p.2) ≫ (symmetricLaws.headSwap (v c) (v a) (x i)).inv) ∈
      A.system.hom (c,a,i) (c,b,j) at hu
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, smul_smul,
    ← Matrix.mul_assoc, Category.assoc] at hu
  have hz := A.close c _ hu
  rw [map_smul] at hz
  exact hz

theorem triple_mem {a b c : κ} {i j l : ι} (p) (q)
    (hp : p ∈ M.hom (a,l) (c,j)) (hq : q ∈ M.hom (b,l) (c,i)) :
    ((s c a * s c b) • s a b • matrixBiInside (matrixBiCrossed p.1 q.1),
      symmetricLaws.biCloseInside (x j) (x i) (v a) (v b) (v c)
        (symmetricLaws.biCrossed (v a) (v b) (x l) p.2 q.2)) ∈ M.hom (a,i) (b,j) := by
  have ht := A.inside_mem h _ (A.crossed_mem h p q hp hq)
  simpa only [matrixBiInside, Matrix.mul_smul, Matrix.smul_mul, map_smul] using ht

end BlockFront
end MorphismDiagrams
end Wormholes.TracePairingData
