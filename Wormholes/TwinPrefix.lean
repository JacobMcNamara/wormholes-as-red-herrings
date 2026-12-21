module

public import Wormholes.PrefixSlice
public import Wormholes.DoubleFront

/-!
# Comparing two consecutive additions of a leading sector

The two copies of the singly extended system agree. On the doubly
extended objects the system includes the signed transposition.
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


variable {diagrams symmetricLaws v B} (A : diagrams.Prefix symmetricLaws v B) (e : ℂ)

set_option maxHeartbeats 2000000

structure TwinPrefix where
  next : A.system.Prefix symmetricLaws v B
  single : ∀ i j, next.slice.hom (.inl i) (.inl j) = A.slice.hom i j
  swap : ∀ i, (e • matrixHeadSwap B B (E i), (symmetricLaws.headSwap v v (x i)).hom) ∈
    next.slice.hom (.inr i) (.inr i)

namespace TwinPrefix

variable {A e} (D : TwinPrefix A e)

def double : DoubleFront symmetricLaws v B A.slice e where
  system := {
    hom := fun i j => D.next.slice.hom (.inr i) (.inr j)
    identity := fun i => D.next.slice.identity (.inr i)
    dagger := fun {i j} p hp => D.next.slice.dagger (i := .inr i) (j := .inr j) p hp
    comp := fun {i j k} p q hp hq =>
      D.next.slice.comp (i := .inr i) (j := .inr j) (k := .inr k) p q hp hq
    gram := fun i j p hp q hq => D.next.slice.gram (.inr i) (.inr j) p hp q hq }
  pad := fun {i j} p hp => D.next.slice_pad (i := .inr i) (j := .inr j) p hp
  close := fun {i j} p hp => D.next.slice_close (i := .inr i) (j := .inr j) p hp
  swap := D.swap

include D in
theorem mixed_close {i j k}
    (g : MatrixMorphismPair (X i) (symmetricLaws.prod V (X k)) (E i) (B × E k))
    (p : MatrixMorphismPair (symmetricLaws.prod V (X j)) (symmetricLaws.prod V (X i)) (B × E j) (B × E i))
    (hg : g ∈ A.leading.hom k i) (hp : p ∈ A.slice.hom i j) :
    (matrixPartialTraceLeft (E j) (B × E k) B
      ((e • matrixHeadSwap B B (E k)) * ((1 : Matrix B B ℂ) ⊗ₖ g.1) * p.1),
      symmetricLaws.leftTrace (x j) (symmetricLaws.prodHSProjector v (x k)) v
        (p.2 ≫ symmetricLaws.tensorMap (𝟙 V) g.2 ≫ (symmetricLaws.headSwap v v (x k)).hom)) ∈ A.leading.hom
          k j := by
  rw [← D.single] at hp
  have hg' := D.next.slice_pad (i := .inr k) (j := .inl i) g hg
  have hg'' := D.next.slice.comp _ _ (D.swap k) hg'
  exact D.next.slice_close (i := .inr k) (j := .inl j) _
    (D.next.slice.comp _ p hg'' hp)

include D in
theorem mixed_crossed (h : CrossingLaws symmetricLaws v e) {i j k}
    (f : MatrixMorphismPair (X j) (symmetricLaws.prod V (X k)) (E j) (B × E k))
    (g : MatrixMorphismPair (X i) (symmetricLaws.prod V (X k)) (E i) (B × E k))
    (hf : f ∈ A.leading.hom k j) (hg : g ∈ A.leading.hom k i) :
    (e • matrixCrossed f.1 g.1,symmetricLaws.crossed v (x k) f.2 g.2) ∈ A.slice.hom i j := by
  have hf' := D.next.slice_pad (i := .inr k) (j := .inl j) f hf
  have hg' := D.next.slice_pad (i := .inl i) (j := .inr k) _
    (A.system.dagger (i := .inr k) (j := .inl i) g hg)
  have hs := D.swap k
  rw [← h.invol (x k)] at hs
  have hr := D.next.slice.comp _ _ (D.next.slice.comp _ _ hg' hs) hf'
  change ((((1 : Matrix B B ℂ) ⊗ₖ g.1ᴴ) * (e • matrixHeadSwap B B (E k))) *
      ((1 : Matrix B B ℂ) ⊗ₖ f.1), symmetricLaws.crossed v (x k) f.2 g.2) ∈
        D.next.slice.hom (.inl i) (.inl j) at hr
  rw [Matrix.mul_smul, Matrix.smul_mul, D.single] at hr
  exact hr

end TwinPrefix
end MorphismDiagrams
end Wormholes.TracePairingData
