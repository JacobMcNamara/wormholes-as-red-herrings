module

public import Wormholes.DualizeTensorFactor
public import Wormholes.MorphismPartialDuality

/-!
# Morphisms into mixed tensor powers

Partial duality describes a morphism O ⟶ μ^⊗n ⊗ (μ^⊗a)^∨
by a morphism μ^⊗n ⟶ μ^⊗a ⊗ O. The equivalence below includes
the adjoint. The product formula compares two such morphisms.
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


variable (unitorLaws : boundaryOps.UnitorLaws) (i : sectors.Index)
  {O : ProjectorImage bordisms partitionFunction traceFolds} (o : O.HSProjector)

/-- Parametrize all morphisms from O to the mixed tensor power (a,n). -/
def mixedPowerMorphism (a n : ℕ) :
    (symmetricLaws.powerObj sectors i n ⟶ symmetricLaws.prod (symmetricLaws.powerObj sectors i a) O) ≃
      (O ⟶ symmetricLaws.mixedPower sectors i (a,n)) :=
  symmetricLaws.dualizedMorphism (symmetricLaws.powerHSProjector sectors i n)
    (symmetricLaws.powerHSProjector sectors i a) o

variable (hc : ∀ a b, symmetricLaws.DualityTensorIdentity (symmetricLaws.powerHSProjector sectors i a)
  (symmetricLaws.powerHSProjector sectors i b))

include hc in
theorem positiveOfMixed_product (a b n m : ℕ)
    (f : symmetricLaws.powerObj sectors i n ⟶ symmetricLaws.prod (symmetricLaws.powerObj sectors i a) O)
    (g : symmetricLaws.powerObj sectors i m ⟶ symmetricLaws.prod (symmetricLaws.powerObj sectors i b) O) :
    symmetricLaws.positiveOfMixed sectors unitorLaws i b a n m
      (imageDagger partitionFunction traceFolds (symmetricLaws.mixedPowerMorphism sectors i o b m g) ≫
        symmetricLaws.mixedPowerMorphism sectors i o a n f) =
      (symmetricLaws.powerAppend sectors unitorLaws i a m).inv ≫
        symmetricLaws.biCrossed (symmetricLaws.powerHSProjector sectors i b)
          (symmetricLaws.powerHSProjector sectors i a) o g f ≫
          (symmetricLaws.powerAppend sectors unitorLaws i b n).hom := by
  unfold positiveOfMixed mixedPowerMorphism
  rw [symmetricLaws.undoPartialTransposeBetween_dualizedMorphism _ _ _ _ _ (hc a b)]


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
