module

public import Wormholes.MorphismLink
public import Wormholes.DualizeFirstOutput
public import Wormholes.MatrixDualizeFirstOutput

/-!
# Positive inputs for extending a diagram system by a dual factor

The only additional spaces used here have one extra positive output.
They admit composition with existing diagrams. Closing the leading
output of a product with an adjoint must give a diagram in the original family.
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

/-- Paired spaces of maps with an additional positive output. -/
structure Leading where
  hom : ∀ i j, Submodule ℂ (MatrixMorphismPair (X j) (symmetricLaws.prod V (X i)) (E j) (B × E i))
  post : ∀ {i j k} (a : MatrixMorphismPair (X j) (X i) (E j) (E i))
    (b : MatrixMorphismPair (X k) (symmetricLaws.prod V (X j)) (E k) (B × E j)),
    a ∈ diagrams.hom i j → b ∈ hom j k →
    (((1 : Matrix B B ℂ) ⊗ₖ a.1) * b.1,b.2 ≫ symmetricLaws.tensorMap (𝟙 V) a.2) ∈ hom i k
  pre : ∀ {i j k} (a : MatrixMorphismPair (X j) (symmetricLaws.prod V (X i)) (E j) (B × E i))
    (b : MatrixMorphismPair (X k) (X j) (E k) (E j)),
    a ∈ hom i j → b ∈ diagrams.hom j k → (a.1 * b.1,b.2 ≫ a.2) ∈ hom i k
  close : ∀ {i j k} (a : MatrixMorphismPair (X k) (symmetricLaws.prod V (X i)) (E k) (B × E i))
    (b : MatrixMorphismPair (X k) (symmetricLaws.prod V (X j)) (E k) (B × E j)),
    a ∈ hom i k → b ∈ hom j k →
    (matrixPartialTraceLeft (E j) (E i) B (a.1 * b.1ᴴ),
      symmetricLaws.leftTrace (x j) (x i) v (imageDagger partitionFunction traceFolds b.2 ≫
        a.2)) ∈ diagrams.hom i j

namespace Leading

variable (X E x) in
def dualizeFirstOutput (i j : ι) :
    MatrixMorphismPair (X j) (symmetricLaws.prod V (X i)) (E j) (B × E i) →ₗ[ℂ]
      MatrixMorphismPair (symmetricLaws.prod (X j) (symmetricLaws.dualObj v)) (X i) (E j × B) (E i) where
  toFun a := (matrixDualizeFirstOutput (E j) (E i) B a.1,symmetricLaws.dualizeFirstOutput (x i) v (x j) a.2)
  map_add' a b := by simp [BoundaryOps.SymmetricLaws.dualizeFirstOutput, Preadditive.add_comp]
  map_smul' c a := by simp [BoundaryOps.SymmetricLaws.dualizeFirstOutput, Linear.smul_comp]

end Leading
end MorphismDiagrams
end Wormholes.TracePairingData
