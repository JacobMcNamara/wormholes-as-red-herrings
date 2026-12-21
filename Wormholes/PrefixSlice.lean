module

public import Wormholes.Prefix
public import Wormholes.MorphismRegroup

/-!
# The prefixed slice of a diagram extension

Restricting the extension to its prefixed labels gives another arrow
diagram system. Its hom spaces retain exactly the padding and closing
operations supplied by the extension.
-/

@[expose] public noncomputable section

open CategoryTheory Matrix
open scoped Classical Kronecker

namespace Wormholes.TracePairingData.MorphismDiagrams

universe u

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {partitionFunction :
    PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData}
    {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  {ι : Type*} {X : ι → ProjectorImage bordisms partitionFunction traceFolds}
  {E : ι → Type u} [∀ i, Fintype (E i)] {x : ∀ i, (X i).HSProjector}
  {V : ProjectorImage bordisms partitionFunction traceFolds} {diagrams : MorphismDiagrams X E x}
  {symmetricLaws : boundaryOps.SymmetricLaws} {v : V.HSProjector} {B : Type u} [Fintype B]

namespace Prefix

variable (A : diagrams.Prefix symmetricLaws v B)

set_option maxHeartbeats 1000000
/-- The diagram system on the objects with one additional leading factor. -/
def slice : MorphismDiagrams (fun i => symmetricLaws.prod V (X i)) (fun i => B × E i)
    (fun i => symmetricLaws.prodHSProjector v (x i)) where
  hom i j := by
    have s := A.system.hom (.inr i) (.inr j)
    dsimp only [sumObj, Sum.elim, joinIx] at s
    exact s
  identity i := A.system.identity (.inr i)
  dagger := by
    intro i j p hp
    exact A.system.dagger (i := .inr i) (j := .inr j) p hp
  comp := by
    intro i j k p q hp hq
    exact A.system.comp (i := .inr i) (j := .inr j) (k := .inr k) p q hp hq
  gram := by
    intro i j p hp q hq
    exact A.system.gram (.inr i) (.inr j) p hp q hq

/-- Restriction preserves the prefixed hom spaces exactly. -/
theorem slice_hom (i j : ι) :
    A.slice.hom i j = A.system.hom (.inr i) (.inr j) := rfl

/-- Padding an original diagram gives a diagram in the prefixed slice. -/
theorem slice_pad {i j : ι} (p : MatrixMorphismPair (X j) (X i) (E j) (E i))
    (hp : p ∈ diagrams.hom i j) :
    ((1 : Matrix B B ℂ) ⊗ₖ p.1, symmetricLaws.tensorMap (𝟙 V) p.2) ∈ A.slice.hom i j :=
  A.pad p hp

/-- Tracing over the first factor gives a diagram in the original family. -/
theorem slice_close {i j : ι}
    (p : MatrixMorphismPair (symmetricLaws.prod V (X j)) (symmetricLaws.prod V (X i)) (B × E j) (B × E i))
    (hp : p ∈ A.slice.hom i j) :
    (matrixPartialTraceLeft (E j) (E i) B p.1, symmetricLaws.leftTrace (x j) (x i) v p.2) ∈ diagrams.hom i j :=
  A.close p hp

end Prefix
end Wormholes.TracePairingData.MorphismDiagrams
