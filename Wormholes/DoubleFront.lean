module

public import Wormholes.PartialTraceSimple
public import Wormholes.MatrixPartialTransposeProduct
public import Wormholes.Prefix

/-!
# Two successive positive factors

To add a dual factor it suffices to compare diagrams on the positive
extensions with one and two new factors. The inputs use only the
positive spaces. A transposition on the first two factors carries the
parity sign of their common sector.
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

/-- The labels with one new positive output, without an ambient extension. -/
abbrev Front (x : ∀ i, (X i).HSProjector) (E : ι → Type u) [∀ i, Fintype (E i)]
    (symmetricLaws : boundaryOps.SymmetricLaws) (v : V.HSProjector) (B : Type u) [Fintype B] :=
  MorphismDiagrams (fun i => symmetricLaws.prod V (X i)) (fun i => B × E i) (fun i =>
    symmetricLaws.prodHSProjector v (x i))

variable (M : Front x E symmetricLaws v B) (e : ℂ)

structure DoubleFront where
  system : Front (fun i => symmetricLaws.prodHSProjector v (x i)) (fun i => B × E i) symmetricLaws v B
  pad : ∀ {i j} (p : MatrixMorphismPair (symmetricLaws.prod V (X j)) (symmetricLaws.prod V (X i)) (B × E j)
    (B × E i)),
    p ∈ M.hom i j →
    ((1 : Matrix B B ℂ) ⊗ₖ p.1, symmetricLaws.tensorMap (𝟙 V) p.2) ∈ system.hom i j
  close : ∀ {i j} (p : MatrixMorphismPair (symmetricLaws.prod V (symmetricLaws.prod V (X j)))
    (symmetricLaws.prod V (symmetricLaws.prod V (X i)))
      (B × (B × E j)) (B × (B × E i))), p ∈ system.hom i j →
    (matrixPartialTraceLeft (B × E j) (B × E i) B p.1,
      symmetricLaws.leftTrace (symmetricLaws.prodHSProjector v (x j)) (symmetricLaws.prodHSProjector v
        (x i)) v p.2) ∈ M.hom i j
  swap : ∀ i, (e • matrixHeadSwap B B (E i), (symmetricLaws.headSwap v v (x i)).hom) ∈ system.hom i i

/-- The structural and scalar laws used on the sector being moved. -/
structure CrossingLaws : Prop where
  sq : e ^ 2 = 1
  trace : symmetricLaws.PartialTraceOfSymmetry v e
  invol : symmetricLaws.SelfSwap v
  dualityTensor : symmetricLaws.DualityTensorIdentity v v
  square : symmetricLaws.SwapSquare v v

namespace CrossingLaws

variable {symmetricLaws v e} (h : CrossingLaws symmetricLaws v e)
include h

theorem real : star e = e := by
  rcases sq_eq_one_iff.mp h.sq with he|he <;> simp [he]

theorem nonzero : e ≠ 0 := by
  rcases sq_eq_one_iff.mp h.sq with he|he <;> simp [he]

theorem mul_self : e * e = 1 := by rw [← pow_two, h.sq]

end CrossingLaws

theorem sectorLaws (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (twistLaws :
    boundaryOps.TwistLaws) (i : sectors.Index)
    (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
      (disjointUnion.obj A B))
    (hc : symmetricLaws.DualityTensorIdentity ((sectors.rep i).hsProjector cylinders (sectors.minimal i))
      ((sectors.rep i).hsProjector cylinders (sectors.minimal i)))
    (hp : symmetricLaws.AssocPentagon (partitionFunction := partitionFunction) (traceFolds := traceFolds)) :
    CrossingLaws symmetricLaws ((sectors.rep i).hsProjector cylinders (sectors.minimal i))
      (symmetricLaws.sign twistLaws sectors i) where
  sq := symmetricLaws.sign_sq twistLaws sectors i
  trace := symmetricLaws.sectorPartialTraceOfSymmetry sectors twistLaws i
  invol := symmetricLaws.selfSwap_of_inverse _ hi
  dualityTensor := hc
  square := symmetricLaws.swapSquare_of_pentagon _ _ hp

end MorphismDiagrams
end Wormholes.TracePairingData
