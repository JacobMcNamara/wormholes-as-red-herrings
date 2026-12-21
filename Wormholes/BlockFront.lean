module

public import Wormholes.BiDagger
public import Wormholes.MatrixBiProduct

/-!
# Positive comparisons with variable leading blocks

The first family is indexed by one leading block and a spectator.
The second has two leading blocks. The only relations between these
families are adding or tracing out a block and exchanging two blocks.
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

abbrev BlockRows (x : ∀ i, (X i).HSProjector) (E : ι → Type u) [∀ i, Fintype (E i)]
    (symmetricLaws : boundaryOps.SymmetricLaws) (v : ∀ a, (V a).HSProjector) (B : κ → Type u)
      [∀ a, Fintype (B a)] :=
  MorphismDiagrams (fun d : κ × ι => symmetricLaws.prod (V d.1) (X d.2))
    (fun d => B d.1 × E d.2) (fun d => symmetricLaws.prodHSProjector (v d.1) (x d.2))

variable (v B) (M : BlockRows x E symmetricLaws v B) (s : κ → κ → ℂ)

structure BlockFront where
  system : BlockRows (fun d : κ × ι => symmetricLaws.prodHSProjector (v d.1) (x d.2))
    (fun d => B d.1 × E d.2) symmetricLaws v B
  pad : ∀ (c : κ) {i j : κ × ι} (p) (_ : p ∈ M.hom i j),
    ((1 : Matrix (B c) (B c) ℂ) ⊗ₖ p.1, symmetricLaws.tensorMap (𝟙 (V c)) p.2) ∈
      system.hom (c,i) (c,j)
  close : ∀ (c : κ) {i j : κ × ι} (p) (_ : p ∈ system.hom (c,i) (c,j)),
    (matrixPartialTraceLeft (B j.1 × E j.2) (B i.1 × E i.2) (B c) p.1,
      symmetricLaws.leftTrace (symmetricLaws.prodHSProjector (v j.1) (x j.2)) (symmetricLaws.prodHSProjector
        (v i.1) (x i.2))
        (v c) p.2) ∈ M.hom i j
  swap : ∀ (a b : κ) (i : ι), (s a b • matrixHeadSwap (B a) (B b) (E i),
    (symmetricLaws.headSwap (v a) (v b) (x i)).hom) ∈ system.hom (b,a,i) (a,b,i)

structure BlockLaws : Prop where
  diagonal : ∀ a, CrossingLaws symmetricLaws (v a) (s a a)
  sq : ∀ a b, s a b ^ 2 = 1
  symm : ∀ a b, s a b = s b a
  inverse : ∀ a b {Y : ProjectorImage bordisms partitionFunction traceFolds} (y : Y.HSProjector),
    (symmetricLaws.headSwap (v a) (v b) y).inv = (symmetricLaws.headSwap (v b) (v a) y).hom
  dualityTensor : ∀ a b, symmetricLaws.DualityTensorIdentity (v a) (v b)
  square : ∀ a b c, symmetricLaws.BiSwapSquare (v a) (v b) (v c)

namespace BlockLaws
variable {symmetricLaws v s} (h : BlockLaws symmetricLaws v s)
include h

theorem real (a b : κ) : star (s a b) = s a b := by
  rcases sq_eq_one_iff.mp (h.sq a b) with e|e <;> simp [e]

theorem mul_self (a b : κ) : s a b * s a b = 1 := by
  rw [← pow_two, h.sq]

theorem dagger (a b : κ) {X Y : ProjectorImage bordisms partitionFunction traceFolds}
    (x : X.HSProjector) (y : Y.HSProjector) (p : symmetricLaws.prod (V b) X ⟶ symmetricLaws.prod (V a) Y) :
    symmetricLaws.partialTransposeBetween y x (v b) (v a) (imageDagger partitionFunction traceFolds p) =
      imageDagger partitionFunction traceFolds (symmetricLaws.partialTransposeBetween x y (v a) (v b) p) :=
  symmetricLaws.partialTransposeBetween_dagger x y (v a) (v b) (h.diagonal a) (h.inverse b a x)
    (h.dualityTensor b a) (h.dualityTensor a b) (h.square b a a) p

end BlockLaws

end MorphismDiagrams
end Wormholes.TracePairingData
