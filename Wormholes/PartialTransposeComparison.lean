module

public import Wormholes.DualizeFirstOutputComposition
public import Wormholes.DualizeFirstOutputMatrixProduct
public import Wormholes.DoubleFront

/-!
# Comparing partial transpose on matrices and on morphisms

For the comparison with matrices, multiply the ordinary partial
transpose by the statistics sign e. In the second formula the
exchange also contributes e, so the two signs cancel by e² = 1.
-/

@[expose] public noncomputable section

open CategoryTheory Matrix
open scoped Classical Kronecker

namespace Wormholes.TracePairingData.MorphismDiagrams

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} {ι : Type*} {X : ι → ProjectorImage bordisms partitionFunction traceFolds}
  {E : ι → Type*} [∀ i, Fintype (E i)]
  {V : ProjectorImage bordisms partitionFunction traceFolds}
  (symmetricLaws : boundaryOps.SymmetricLaws) (v : V.HSProjector) (B : Type*) [Fintype B]
  (e : ℂ) (x : ∀ i, (X i).HSProjector) (h : CrossingLaws symmetricLaws v e)

include h

/-- Express precomposition by a partial transpose using the symmetry
and a partial trace. The two formulas agree under the matrix comparison. -/
theorem partialTranspose_dualizeFirstOutput_pair {i j k : ι}
    (g : MatrixMorphismPair (X i) (symmetricLaws.prod V (X k)) (E i) (B × E k))
    (p : MatrixMorphismPair (symmetricLaws.prod V (X j)) (symmetricLaws.prod V (X i)) (B × E j) (B × E i)) :
    (matrixDualizeFirstOutput (E i) (E k) B g.1 * (e • matrixPartialTranspose (E j) (E i) B p.1),
      symmetricLaws.partialTranspose (x j) (x i) v p.2 ≫ symmetricLaws.dualizeFirstOutput (x k) v (x i) g.2) =
    (matrixDualizeFirstOutput (E j) (E k) B
      (matrixPartialTraceLeft (E j) (B × E k) B
        ((e • matrixHeadSwap B B (E k)) * ((1 : Matrix B B ℂ) ⊗ₖ g.1) * p.1)),
      symmetricLaws.dualizeFirstOutput (x k) v (x j)
        (symmetricLaws.leftTrace (x j) (symmetricLaws.prodHSProjector v (x k)) v
          (p.2 ≫ symmetricLaws.tensorMap (𝟙 V) g.2 ≫ (symmetricLaws.headSwap v v (x k)).hom))) := by
  apply Prod.ext
  · simp only [Matrix.smul_mul, map_smul, matrixPartialTranspose_dualizeFirstOutput, Matrix.mul_smul]
  · exact symmetricLaws.partialTranspose_dualizeFirstOutput (x j) (x i) v (x k) h.dualityTensor p.2 g.2

/-- Use the symmetry on V ⊔ V and then take the partial transpose.
The result factors through Xₖ, and through the corresponding space on the matrix side. -/
theorem partialTranspose_crossed_pair {i j k : ι}
    (f : MatrixMorphismPair (X j) (symmetricLaws.prod V (X k)) (E j) (B × E k))
    (g : MatrixMorphismPair (X i) (symmetricLaws.prod V (X k)) (E i) (B × E k)) :
    (e • matrixPartialTranspose (E j) (E i) B (e • matrixCrossed f.1 g.1),
      symmetricLaws.partialTranspose (x j) (x i) v (symmetricLaws.crossed v (x k) f.2 g.2)) =
    ((matrixDualizeFirstOutput (E i) (E k) B g.1)ᴴ * matrixDualizeFirstOutput (E j) (E k) B f.1,
      symmetricLaws.dualizeFirstOutput (x k) v (x j) f.2 ≫
        imageDagger partitionFunction traceFolds (symmetricLaws.dualizeFirstOutput (x k) v (x i) g.2)) := by
  apply Prod.ext
  · change e • (e • matrixPartialTranspose (E j) (E i) B (matrixCrossed f.1 g.1)) = _
    rw [smul_smul, h.mul_self, one_smul]
    exact matrixPartialTranspose_crossed f.1 g.1
  · exact symmetricLaws.partialTranspose_crossed (x j) (x i) v (x k) h.dualityTensor f.2 g.2

end Wormholes.TracePairingData.MorphismDiagrams
