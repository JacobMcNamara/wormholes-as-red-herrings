module

public import Wormholes.MixedPowerEvaluation
public import Wormholes.SweepIso

/-!
# Transport a mixed map by exchanging a single positive letter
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

def positiveOfMixedEquiv (a b m l : ℕ) :
    (symmetricLaws.mixedPower sectors i (a,l) ⟶ symmetricLaws.mixedPower sectors i (b,m)) ≃
      (symmetricLaws.powerObj sectors i (l+b) ⟶ symmetricLaws.powerObj sectors i (m+a)) where
  toFun := symmetricLaws.positiveOfMixed sectors unitorLaws i a b m l
  invFun g := symmetricLaws.partialTransposeBetween (symmetricLaws.powerHSProjector sectors i l)
    (symmetricLaws.powerHSProjector sectors i m)
    (symmetricLaws.powerHSProjector sectors i a) (symmetricLaws.powerHSProjector sectors i b)
      ((symmetricLaws.powerAppend sectors unitorLaws i b l).hom ≫ g ≫
        (symmetricLaws.powerAppend sectors unitorLaws i a m).inv)
  left_inv f := by
    simp only [positiveOfMixed, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
      Category.comp_id, symmetricLaws.partialTransposeBetween_undoPartialTransposeBetween]
  right_inv g := by
    simp only [positiveOfMixed, symmetricLaws.undoPartialTransposeBetween_partialTransposeBetween,
      Category.assoc, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id, Category.comp_id]

def dualizeTensorFactor (a b n m : ℕ) :
    (symmetricLaws.mixedPower sectors i (b,m) ⟶ symmetricLaws.mixedPower sectors i (a,n+1)) ≃
      (symmetricLaws.mixedPower sectors i (b+1,m) ⟶ symmetricLaws.mixedPower sectors i (a,n)) :=
  (symmetricLaws.positiveOfMixedEquiv sectors unitorLaws i b a (n+1) m).trans
    ((Equiv.mk
      (fun f => f ≫ (symmetricLaws.moveFirstFactorIso sectors unitorLaws i b n).inv)
      (fun f => f ≫ (symmetricLaws.moveFirstFactorIso sectors unitorLaws i b n).hom)
      (fun _ => by simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])
      (fun _ => by simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id])).trans
        (symmetricLaws.positiveOfMixedEquiv sectors unitorLaws i (b+1) a n m).symm)

theorem positiveOfMixed_dualizeTensorFactor (a b n m : ℕ)
    (f : symmetricLaws.mixedPower sectors i (b,m) ⟶ symmetricLaws.mixedPower sectors i (a,n+1)) :
    symmetricLaws.positiveOfMixed sectors unitorLaws i (b+1) a n m (symmetricLaws.dualizeTensorFactor sectors
      unitorLaws i a b n m f) =
      symmetricLaws.positiveOfMixed sectors unitorLaws i b a (n+1) m f ≫
        (symmetricLaws.moveFirstFactorIso sectors unitorLaws i b n).inv :=
  (symmetricLaws.positiveOfMixedEquiv sectors unitorLaws i (b+1) a n m).apply_symm_apply _


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
