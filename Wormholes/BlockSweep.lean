module

public import Wormholes.HeadCoherence
public import Wormholes.PowerAppend

/-!
# Transport of a swap of two entire powers to a single word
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
  (h : symmetricLaws.HeadCoherence (partitionFunction := partitionFunction) (traceFolds :=
    traceFolds) unitorLaws)
  (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
    (disjointUnion.obj A B))

def blockSweep (a b m : ℕ) : symmetricLaws.powerObj sectors i (m+b+a) ⟶ symmetricLaws.powerObj sectors i
    (m+a+b) :=
  (symmetricLaws.powerAppend sectors unitorLaws i a (m+b)).inv ≫
    symmetricLaws.tensorMap (𝟙 (symmetricLaws.powerObj sectors i a))
      (symmetricLaws.powerAppend sectors unitorLaws i b m).inv ≫
      (symmetricLaws.headSwap (symmetricLaws.powerHSProjector sectors i a)
        (symmetricLaws.powerHSProjector sectors i b) (symmetricLaws.powerHSProjector sectors i m)).hom ≫
        symmetricLaws.tensorMap (𝟙 (symmetricLaws.powerObj sectors i b))
          (symmetricLaws.powerAppend sectors unitorLaws i a m).hom ≫
          (symmetricLaws.powerAppend sectors unitorLaws i b (m+a)).hom

theorem leftTensor_comp {X Y J V : ProjectorImage bordisms partitionFunction traceFolds} (f : X ⟶ Y)
    (g : Y ⟶ J) :
    symmetricLaws.tensorMap (𝟙 V) (f ≫ g) = symmetricLaws.tensorMap (𝟙 V) f ≫ symmetricLaws.tensorMap
      (𝟙 V) g := by
  simp only [tensorMap, ← TensorData.PartialComposition.tensorHom_comp, Category.id_comp]

@[reassoc] theorem leftTensor_cancel {X Y V : ProjectorImage bordisms partitionFunction traceFolds} (e : X ≅ Y) :
    symmetricLaws.tensorMap (𝟙 V) e.hom ≫ symmetricLaws.tensorMap (𝟙 V) e.inv = 𝟙 (symmetricLaws.prod V X) := by
  rw [← symmetricLaws.leftTensor_comp, Iso.hom_inv_id, tensorMap, TensorData.PartialComposition.tensorHom_id]

include h in
theorem blockSweep_zero (b m : ℕ) : symmetricLaws.blockSweep sectors unitorLaws i 0 b m = 𝟙 _ := by
  let z := ProjectorImage.emptyHSProjector partitionFunction traceFolds spatial
  let w := symmetricLaws.powerHSProjector sectors i b
  let x := symmetricLaws.powerHSProjector sectors i m
  let y := symmetricLaws.powerHSProjector sectors i (m+b)
  let e := symmetricLaws.powerAppend sectors unitorLaws i b m
  change (symmetricLaws.unitLIso y unitorLaws).hom ≫ symmetricLaws.tensorMap (𝟙 (identityProjector
    partitionFunction traceFolds spatial.empty)) e.inv ≫
    (symmetricLaws.headSwap z w x).hom ≫ symmetricLaws.tensorMap (𝟙 (symmetricLaws.powerObj sectors i b))
      (symmetricLaws.unitLIso x unitorLaws).inv ≫
    e.hom = 𝟙 _
  rw [h.unit, ← Category.assoc (symmetricLaws.unitLIso y unitorLaws).hom, ← symmetricLaws.unitLIso_natural
    unitorLaws y (symmetricLaws.prodHSProjector w x)]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, symmetricLaws.leftTensor_cancel_assoc, Iso.inv_hom_id]


end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
