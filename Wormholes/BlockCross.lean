module

public import Wormholes.BlockFront

/-!
# The paired spaces for independently varying the two dual factors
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


variable (E x) in
def move (a b : κ) (i j : ι) :
    MatrixMorphismPair (symmetricLaws.prod (V b) (X j)) (symmetricLaws.prod (V a) (X i)) (B b × E j)
      (B a × E i) →ₗ[ℂ]
      MatrixMorphismPair (symmetricLaws.prod (X j) (symmetricLaws.dualObj (v a))) (symmetricLaws.prod (X i)
        (symmetricLaws.dualObj (v b)))
        (E j × B a) (E i × B b) where
  toFun p := (s a b • matrixPartialTransposeBetween (E j) (E i) (B a) (B b) p.1,
    symmetricLaws.partialTransposeBetween (x j) (x i) (v a) (v b) p.2)
  map_add' p q := by
    apply Prod.ext
    · exact smul_add _ (matrixPartialTransposeBetween (E j) (E i) (B a) (B b) p.1)
        (matrixPartialTransposeBetween (E j) (E i) (B a) (B b) q.1)
    · exact symmetricLaws.partialTransposeBetween_add _ _ _ _ _ _
  map_smul' c p := by
    apply Prod.ext
    · exact smul_comm (s a b) c (matrixPartialTransposeBetween (E j) (E i) (B a) (B b) p.1)
    · exact symmetricLaws.partialTransposeBetween_smul _ _ _ _ _ _

def mixed (a b : κ) (i j : ι) := (M.hom (a,i) (b,j)).map (move E x symmetricLaws v B s a b i j)

variable {symmetricLaws v s} (h : BlockLaws symmetricLaws v s)
include h

theorem mixed_gram (a b : κ) (i j : ι) :
    GramMatch (symmetricLaws.prodHSProjector (x j) (symmetricLaws.dualHSProjector (v a)))
      (Y := symmetricLaws.prod (X i) (symmetricLaws.dualObj (v b))) (I := E j × B a) (J := E i × B b)
      (mixed symmetricLaws v B M s a b i j : Set _) := by
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
  change ((s a b • matrixPartialTransposeBetween (E j) (E i) (B a) (B b) p.1)ᴴ *
      (s a b • matrixPartialTransposeBetween (E j) (E i) (B a) (B b) q.1)).trace =
    inner ℂ ((symmetricLaws.prodHSProjector (x j) (symmetricLaws.dualHSProjector (v a))).outKet
      (symmetricLaws.partialTransposeBetween (x j) (x i) (v a) (v b) p.2))
      ((symmetricLaws.prodHSProjector (x j) (symmetricLaws.dualHSProjector (v a))).outKet
        (symmetricLaws.partialTransposeBetween (x j) (x i) (v a) (v b) q.2))
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    h.real, h.mul_self, one_smul, matrixPartialTransposeBetween_pairing, symmetricLaws.partialTransposeBetween_inner]
  exact M.gram (a,i) (b,j) p hp q hq

end BlockRows
end MorphismDiagrams
end Wormholes.TracePairingData
