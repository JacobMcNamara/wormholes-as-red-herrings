module

public import Wormholes.MixedPowerMorphisms

/-!
# Transporting cross products of mixed amplitudes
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

def powerFirst (a n : ℕ) (r : symmetricLaws.prod (sectors.rep i) O ⟶ O)
    (f : symmetricLaws.powerObj sectors i n ⟶ symmetricLaws.prod (symmetricLaws.powerObj sectors i a) O) :
    symmetricLaws.powerObj sectors i (n+1) ⟶ symmetricLaws.prod (symmetricLaws.powerObj sectors i a) O :=
  symmetricLaws.raiseFirst (symmetricLaws.powerHSProjector sectors i a) o (repHSProjector cylinders sectors
    i) r f

def powerSecond (b m : ℕ) (r : symmetricLaws.prod (sectors.rep i) O ⟶ O)
    (g : symmetricLaws.powerObj sectors i m ⟶ symmetricLaws.prod (symmetricLaws.powerObj sectors i b) O) :
    symmetricLaws.powerObj sectors i m ⟶ symmetricLaws.prod (symmetricLaws.powerObj sectors i (b+1)) O :=
  symmetricLaws.raiseSecond (symmetricLaws.powerHSProjector sectors i b) o (repHSProjector cylinders sectors
    i) r g

variable (h : symmetricLaws.HeadCoherence (partitionFunction := partitionFunction) (traceFolds :=
  traceFolds) unitorLaws)
  (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
    (disjointUnion.obj A B))
  (hc : ∀ a b, symmetricLaws.DualityTensorIdentity (symmetricLaws.powerHSProjector sectors i a)
    (symmetricLaws.powerHSProjector sectors i b))

include h hi hc in
theorem dualizeTensorFactor_product (a b n m : ℕ)
    (r : symmetricLaws.prod (sectors.rep i) O ⟶ O)
    (f : symmetricLaws.powerObj sectors i n ⟶ symmetricLaws.prod (symmetricLaws.powerObj sectors i a) O)
    (g : symmetricLaws.powerObj sectors i m ⟶ symmetricLaws.prod (symmetricLaws.powerObj sectors i b) O) :
    symmetricLaws.dualizeTensorFactor sectors unitorLaws i a b n m (imageDagger partitionFunction traceFolds
      (symmetricLaws.mixedPowerMorphism sectors i o b m g) ≫
      symmetricLaws.mixedPowerMorphism sectors i o a (n+1) (symmetricLaws.powerFirst sectors i o a n r f)) =
      imageDagger partitionFunction traceFolds (symmetricLaws.mixedPowerMorphism sectors i o (b+1) m
        (symmetricLaws.powerSecond sectors i o b m r g)) ≫
        symmetricLaws.mixedPowerMorphism sectors i o a n f := by
  apply (symmetricLaws.positiveOfMixedEquiv sectors unitorLaws i (b+1) a n m).injective
  change symmetricLaws.positiveOfMixed sectors unitorLaws i (b+1) a n m _ = symmetricLaws.positiveOfMixed
    sectors unitorLaws i (b+1) a n m _
  rw [symmetricLaws.positiveOfMixed_dualizeTensorFactor, symmetricLaws.positiveOfMixed_product sectors
    unitorLaws i o hc,
    symmetricLaws.positiveOfMixed_product sectors unitorLaws i o hc, Category.assoc, Category.assoc,
      symmetricLaws.append_moveFirstFactor_inv sectors unitorLaws i hi]
  have he := symmetricLaws.biCrossed_raise (symmetricLaws.powerHSProjector sectors i n)
    (symmetricLaws.powerHSProjector sectors i a)
    (symmetricLaws.powerHSProjector sectors i b) o (repHSProjector cylinders sectors i) unitorLaws h hi r f g
  erw [← Category.assoc (symmetricLaws.biCrossed (symmetricLaws.powerHSProjector sectors i b)
    (symmetricLaws.powerHSProjector sectors i a) o g
    (symmetricLaws.powerFirst sectors i o a n r f))]
  exact congrArg (fun z => (symmetricLaws.powerAppend sectors unitorLaws i a m).inv ≫ z ≫
    (symmetricLaws.powerAppend sectors unitorLaws i (b+1) n).hom) he


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
