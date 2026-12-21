module

public import Wormholes.Prefix
public import Wormholes.MatrixTrailing

/-!
# Pairings of padded arrows with arbitrary diagrams

The amplified diagrams sit in the enlarged system. On those diagrams
the trace pairing of the transfer reduces to an original pairing.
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

namespace Prefix

variable {diagrams symmetricLaws v B} (A : diagrams.Prefix symmetricLaws v B)
  (hv : inner ℂ v.ket v.ket = (Fintype.card B : ℂ))

variable (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)
  (T : ∀ i, sectors.Resolution (X i))
  (T' : ∀ i, sectors.Resolution (symmetricLaws.prod (X i) (symmetricLaws.dualObj v)))

theorem pad_member (i j) (p : MatrixMorphismPair (X j) (X i) (E j) (E i)) (hp : p ∈ diagrams.hom i j) :
    (p.1 ⊗ₖ (1 : Matrix B B ℂ),
      (T' j).decomposition.operator cylinders (T' i).decomposition (symmetricLaws.tensorMap p.2 (𝟙
        (symmetricLaws.dualObj v)))) ∈
      (A.leading.diagrams hv sectors T T').hom (.inr i) (.inr j) := by
  let N := diagrams.amplify symmetricLaws (symmetricLaws.dualHSProjector v) B
    ((symmetricLaws.dualHSProjector_inner v).trans hv)
  apply ((A.leading.link hv).matrix cylinders (symmetricLaws.integralSectorDimensions sectors) T T').top_mem
  apply (N.matrix_mem_iff cylinders (symmetricLaws.integralSectorDimensions sectors) T' i j _).mpr
  exact ⟨_,⟨p,hp,rfl⟩,rfl⟩

abbrev topEval (i j) (g : symmetricLaws.prod (X j) (symmetricLaws.dualObj v) ⟶ symmetricLaws.prod (X i)
    (symmetricLaws.dualObj v)) :=
  (A.leading.diagrams hv sectors T T').transfer (.inr i) (.inr j)
    ((T' j).decomposition.operator cylinders (T' i).decomposition g)

theorem top_pairing (i j) (g : symmetricLaws.prod (X j) (symmetricLaws.dualObj v) ⟶ symmetricLaws.prod (X i)
    (symmetricLaws.dualObj v))
    (p : MatrixMorphismPair (X j) (X i) (E j) (E i)) (hp : p ∈ diagrams.hom i j) :
    (p.1ᴴ * matrixTrail (E j) (E i) B (A.topEval hv sectors T T' i j g)).trace =
      inner ℂ ((x j).outKet p.2) ((x j).outKet (symmetricLaws.rightTrace (x j) (x i)
        (symmetricLaws.dualHSProjector v) g)) := by
  rw [← matrixTrail_pairing, symmetricLaws.rightTrace_pairing]
  exact ((A.leading.diagrams hv sectors T T').transfer_pairing (.inr i) (.inr j)
    ((T' j).decomposition.operator cylinders (T' i).decomposition g) _ (A.pad_member hv sectors T T' i j p
      hp)).trans
    ((T' j).operator_pairing cylinders (symmetricLaws.integralSectorDimensions sectors)
      (symmetricLaws.prodHSProjector (x j) (symmetricLaws.dualHSProjector v))
      (symmetricLaws.prodHSProjector (x i) (symmetricLaws.dualHSProjector v)) (T' i).decomposition _ g)

end Prefix
end MorphismDiagrams
end Wormholes.TracePairingData
