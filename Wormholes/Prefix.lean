module

public import Wormholes.DualizeFirstOutputKernel
public import Wormholes.MorphismSum

/-!
# Diagrams with a positive leading factor

Include a second copy of the labels with one additional output. The
partial trace over that output gives a diagram in the original system,
which is the closure property needed to move an output to a dual input.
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

/-- A diagram extension containing a prefixed copy of the original family. -/
structure Prefix where
  system : MorphismDiagrams (sumObj X (fun i => symmetricLaws.prod V (X i)))
    (joinIx E (fun i => B × E i)) (sumHSProjector x (fun i => symmetricLaws.prodHSProjector v (x i)))
  base : ∀ i j, system.hom (.inl i) (.inl j) = diagrams.hom i j
  pad : ∀ {i j} (p : MatrixMorphismPair (X j) (X i) (E j) (E i)), p ∈ diagrams.hom i j →
    ((1 : Matrix B B ℂ) ⊗ₖ p.1, symmetricLaws.tensorMap (𝟙 V) p.2) ∈ system.hom (.inr i) (.inr j)
  close : ∀ {i j} (p : MatrixMorphismPair (symmetricLaws.prod V (X j)) (symmetricLaws.prod V (X i)) (B × E j)
    (B × E i)),
    p ∈ system.hom (.inr i) (.inr j) →
    (matrixPartialTraceLeft (E j) (E i) B p.1, symmetricLaws.leftTrace (x j) (x i) v p.2) ∈ diagrams.hom i j

namespace Prefix

variable {diagrams symmetricLaws v B} (A : diagrams.Prefix symmetricLaws v B)

set_option maxHeartbeats 1000000 in
def leading : diagrams.Leading symmetricLaws v B where
  hom i j := by
    have s := A.system.hom (.inr i) (.inl j)
    dsimp only [sumObj, Sum.elim, joinIx] at s
    exact s
  post := by
    intro i j k a b ha hb
    exact A.system.comp (i := .inr i) (j := .inr j) (k := .inl k) _ b (A.pad a ha) hb
  pre := by
    intro i j k a b ha hb
    rw [← A.base] at hb
    exact A.system.comp (i := .inr i) (j := .inl j) (k := .inl k) a b ha hb
  close := by
    intro i j k a b ha hb
    exact A.close _ (A.system.comp (i := .inr i) (j := .inl k) (k := .inr j) a _ ha
      (A.system.dagger (i := .inr j) (j := .inl k) b hb))

end Prefix
end MorphismDiagrams
end Wormholes.TracePairingData
