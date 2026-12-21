module

public import Wormholes.ChangeCrossed
public import Wormholes.DualizeTensorFactorComposition

/-!
# Dualizing one tensor factor in a product of morphisms

For r : K ⊗ J → O, take K to be the chosen simple object. Composing
with r on one side and with r† on the other expresses the product
through O in terms of one through J.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws) (sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds)
  (unitorLaws : boundaryOps.UnitorLaws) (i : sectors.Index)
  {J O : ProjectorImage bordisms partitionFunction traceFolds} (j : J.HSProjector) (o : O.HSProjector)

/-- Raise the first test, transferring its reference from `J` to `O`. -/
def powerFirstTo (a n : ℕ) (r : symmetricLaws.prod (sectors.rep i) J ⟶ O)
    (f : symmetricLaws.powerObj sectors i n ⟶ symmetricLaws.prod (symmetricLaws.powerObj sectors i a) J) :
    symmetricLaws.powerObj sectors i (n + 1) ⟶ symmetricLaws.prod (symmetricLaws.powerObj sectors i a) O :=
  symmetricLaws.raiseFirstTo (symmetricLaws.powerHSProjector sectors i a) j (repHSProjector cylinders sectors
    i) r f

/-- Raise the second test, transferring its reference from `O` to `J`. -/
def powerSecondTo (b m : ℕ) (r : symmetricLaws.prod (sectors.rep i) J ⟶ O)
    (g : symmetricLaws.powerObj sectors i m ⟶ symmetricLaws.prod (symmetricLaws.powerObj sectors i b) O) :
    symmetricLaws.powerObj sectors i m ⟶ symmetricLaws.prod (symmetricLaws.powerObj sectors i (b + 1)) J :=
  symmetricLaws.raiseSecondTo (symmetricLaws.powerHSProjector sectors i b) j (repHSProjector cylinders sectors
    i) r g

variable (h : symmetricLaws.HeadCoherence (partitionFunction := partitionFunction) (traceFolds :=
  traceFolds) unitorLaws)
  (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
    (disjointUnion.obj A B))
  (hc : ∀ a b, symmetricLaws.DualityTensorIdentity (symmetricLaws.powerHSProjector sectors i a)
    (symmetricLaws.powerHSProjector sectors i b))

include h hi hc in
/-- Dualizing a tensor factor exchanges composition with r and
composition with r† in the two morphisms. -/
theorem dualizeTensorFactor_productTo (a b n m : ℕ)
    (r : symmetricLaws.prod (sectors.rep i) J ⟶ O)
    (f : symmetricLaws.powerObj sectors i n ⟶ symmetricLaws.prod (symmetricLaws.powerObj sectors i a) J)
    (g : symmetricLaws.powerObj sectors i m ⟶ symmetricLaws.prod (symmetricLaws.powerObj sectors i b) O) :
    symmetricLaws.dualizeTensorFactor sectors unitorLaws i a b n m
        (imageDagger partitionFunction traceFolds (symmetricLaws.mixedPowerMorphism sectors i o b m g) ≫
          symmetricLaws.mixedPowerMorphism sectors i o a (n + 1) (symmetricLaws.powerFirstTo sectors i j a
            n r f)) =
      imageDagger partitionFunction traceFolds
          (symmetricLaws.mixedPowerMorphism sectors i j (b + 1) m (symmetricLaws.powerSecondTo sectors i j
            b m r g)) ≫
        symmetricLaws.mixedPowerMorphism sectors i j a n f := by
  apply (symmetricLaws.positiveOfMixedEquiv sectors unitorLaws i (b + 1) a n m).injective
  change symmetricLaws.positiveOfMixed sectors unitorLaws i (b + 1) a n m _ = symmetricLaws.positiveOfMixed
    sectors unitorLaws i (b + 1) a n m _
  rw [symmetricLaws.positiveOfMixed_dualizeTensorFactor, symmetricLaws.positiveOfMixed_product sectors
    unitorLaws i o hc,
    symmetricLaws.positiveOfMixed_product sectors unitorLaws i j hc, Category.assoc, Category.assoc,
    symmetricLaws.append_moveFirstFactor_inv sectors unitorLaws i hi]
  have he := symmetricLaws.biCrossed_raiseTo (symmetricLaws.powerHSProjector sectors i n)
    (symmetricLaws.powerHSProjector sectors i a)
    (symmetricLaws.powerHSProjector sectors i b) j o (repHSProjector cylinders sectors i) unitorLaws h hi r f g
  erw [← Category.assoc (symmetricLaws.biCrossed (symmetricLaws.powerHSProjector sectors i b)
    (symmetricLaws.powerHSProjector sectors i a) o g
    (symmetricLaws.powerFirstTo sectors i j a n r f))]
  exact congrArg (fun z => (symmetricLaws.powerAppend sectors unitorLaws i a m).inv ≫ z ≫
    (symmetricLaws.powerAppend sectors unitorLaws i (b + 1) n).hom) he

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
