module

public import Wormholes.GramMatch
public import Wormholes.TensoratorComponents

/-!
# Tensor products of Gram comparisons

Tensoring two supported arrows multiplies their ket inner products.
The Kronecker product multiplies the corresponding matrix pairings.
Thus the comparison holds for all pairs of elements of the two sets.
-/

@[expose] public noncomputable section

open Matrix
open scoped Kronecker

namespace Wormholes.TracePairingData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} {X Y V E : ProjectorImage bordisms partitionFunction traceFolds}
  {I J K L : Type*}

namespace BoundaryOps.SymmetricLaws

variable (symmetricLaws : boundaryOps.SymmetricLaws)

/-- Tensor the arrow components and take the Kronecker product of the matrices. -/
def tensorPair (a : MatrixMorphismPair X Y I J) (b : MatrixMorphismPair V E K L) :
    MatrixMorphismPair (symmetricLaws.prod X V) (symmetricLaws.prod Y E) (I × K) (J × L) :=
  (a.1 ⊗ₖ b.1, symmetricLaws.tensorMap a.2 b.2)

def tensorPairs (s : Set (MatrixMorphismPair X Y I J)) (t : Set (MatrixMorphismPair V E K L)) :
    Set (MatrixMorphismPair (symmetricLaws.prod X V) (symmetricLaws.prod Y E) (I × K) (J × L)) :=
  Set.image2 symmetricLaws.tensorPair s t

theorem tensorPair_mem {s : Set (MatrixMorphismPair X Y I J)} {t : Set (MatrixMorphismPair V E K L)}
    {a : MatrixMorphismPair X Y I J} {b : MatrixMorphismPair V E K L} (ha : a ∈ s) (hb : b ∈ t) :
    symmetricLaws.tensorPair a b ∈ symmetricLaws.tensorPairs s t :=
  ⟨a, ha, b, hb, rfl⟩

end BoundaryOps.SymmetricLaws

namespace GramMatch

variable [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  {x : X.HSProjector} {v : V.HSProjector}
  {s : Set (MatrixMorphismPair X Y I J)} {t : Set (MatrixMorphismPair V E K L)}

theorem tensor (hs : GramMatch x s) (symmetricLaws : boundaryOps.SymmetricLaws) (ht : GramMatch v t) :
    GramMatch (symmetricLaws.prodHSProjector x v) (symmetricLaws.tensorPairs s t) := by
  rintro _ ⟨a, ha, b, hb, rfl⟩ _ ⟨c, hc, d, hd, rfl⟩
  change ((a.1 ⊗ₖ b.1)ᴴ * (c.1 ⊗ₖ d.1)).trace =
    inner ℂ ((symmetricLaws.prodHSProjector x v).outKet (symmetricLaws.tensorMap a.2 b.2))
      ((symmetricLaws.prodHSProjector x v).outKet (symmetricLaws.tensorMap c.2 d.2))
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
    hs a ha c hc, ht b hb d hd, symmetricLaws.outKet_tensor x v, symmetricLaws.outKet_tensor x v]
  exact (disjointUnion.tensor_inner partitionFunction _ _ _ _).symm

end GramMatch
end Wormholes.TracePairingData
