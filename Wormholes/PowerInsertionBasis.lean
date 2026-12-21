module

public import Wormholes.OrthonormalInsertions
public import Wormholes.RaisedEvaluation
public import Wormholes.LoweredEvaluation

/-!
# Each simple sector has a complete orthogonal basis of insertions
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds}


open CategoryTheory Matrix
open scoped Kronecker
open scoped Classical

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
    (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)


variable (unitorLaws : boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws) (i : sectors.Index)
  (tri : boundaryOps.Triangles)
  (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
    (disjointUnion.obj A B))
  (hc : ∀ a b, symmetricLaws.DualityTensorIdentity (symmetricLaws.powerHSProjector sectors i a)
    (symmetricLaws.powerHSProjector sectors i b))
  (hp : symmetricLaws.AssocPentagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))
    (hh : symmetricLaws.SwapHexagon (partitionFunction := partitionFunction) (traceFolds := traceFolds))


open MorphismDiagrams

attribute [local irreducible] MorphismDiagrams.eval mixedPowerDiagrams

theorem powerInsertion_orthonormal :
    OrthonormalInsertions (fun c : Fin (sectors.d cylinders i) =>
      symmetricLaws.powerInsertion sectors unitorLaws twistLaws i tri hi hc hp hh (Pi.single c 1))
        (repHSProjector cylinders sectors i) := by
  constructor
  · rintro T J j k l ⟨⟨a,n⟩,f,p⟩ ⟨⟨b,m⟩,g,q⟩
    have ht := symmetricLaws.powerPositive_pair sectors unitorLaws twistLaws i tri hi hc hp hh j T a b n m
      f g k l p q
    by_cases h : k = l
    · rw [ite_eq_left h] at ht ⊢
      exact ht
    · rw [ite_eq_right h] at ht ⊢
      exact ht
  · rintro T J j ⟨⟨a,n⟩,f,p⟩ ⟨⟨b,m⟩,g,q⟩
    exact symmetricLaws.powerNegative_pair sectors unitorLaws twistLaws i tri hi hc hp hh j T a b n m f g p q

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
