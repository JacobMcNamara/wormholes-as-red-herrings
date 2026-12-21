module

public import Wormholes.PowerAppend
public import Wormholes.HeadCoherence

/-!
# Sweeping one factor past a tensor block

Unappend the block, exchange it with the first factor, and append again.
The head coherence identities express this operation as successive head
swaps, with the empty block acting trivially.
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

/-- Move the first simple factor past a block of `b` copies, keeping a
spectator power of length `m` on the right. -/
def moveFirstFactor (unitorLaws : boundaryOps.UnitorLaws) (i : sectors.Index) (b m : ℕ) :
    symmetricLaws.powerObj sectors i ((m + b) + 1) ⟶ symmetricLaws.powerObj sectors i ((m + 1) + b) :=
  symmetricLaws.tensorMap (𝟙 (sectors.rep i)) (symmetricLaws.powerAppend sectors unitorLaws i b m).inv ≫
    (symmetricLaws.headSwap (repHSProjector cylinders sectors i) (symmetricLaws.powerHSProjector sectors i b)
      (symmetricLaws.powerHSProjector sectors i m)).hom ≫
      (symmetricLaws.powerAppend sectors unitorLaws i b (m + 1)).hom

variable (unitorLaws : boundaryOps.UnitorLaws) (i : sectors.Index)
  (h : symmetricLaws.HeadCoherence (partitionFunction := partitionFunction) (traceFolds :=
    traceFolds) unitorLaws)
  (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
    (disjointUnion.obj A B))

include h hi

/-- Moving past an empty block is the identity. -/
@[simp] theorem moveFirstFactor_zero (m : ℕ) :
    symmetricLaws.moveFirstFactor sectors unitorLaws i 0 m = 𝟙 (symmetricLaws.powerObj sectors i (m + 1)) := by
  let v := repHSProjector cylinders sectors i
  let x := symmetricLaws.powerHSProjector sectors i m
  change symmetricLaws.tensorMap (𝟙 (sectors.rep i)) (symmetricLaws.unitLIso x unitorLaws).hom ≫
    (symmetricLaws.headSwap v (ProjectorImage.emptyHSProjector partitionFunction traceFolds spatial) x).hom ≫
      (symmetricLaws.unitLIso (symmetricLaws.prodHSProjector v x) unitorLaws).inv = 𝟙 (symmetricLaws.prod
        (sectors.rep i) (symmetricLaws.powerObj sectors i m))
  rw [symmetricLaws.headSwap_empty_right x v unitorLaws h hi]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  change symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom partitionFunction traceFolds cylinders
    symmetricLaws.coherent.gluing _ _ ≫
    symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom partitionFunction traceFolds cylinders
      symmetricLaws.coherent.gluing _ _ = _
  rw [← TensorData.PartialComposition.tensorHom_comp, Category.id_comp,
    Iso.hom_inv_id, TensorData.PartialComposition.tensorHom_id]

/-- Split off the first factor of the block being crossed. -/
theorem moveFirstFactor_succ (b m : ℕ) :
    symmetricLaws.moveFirstFactor sectors unitorLaws i (b + 1) m =
      (symmetricLaws.headSwap (repHSProjector cylinders sectors i) (repHSProjector cylinders sectors i)
        (symmetricLaws.powerHSProjector sectors i (m + b))).hom ≫
        symmetricLaws.tensorMap (𝟙 (sectors.rep i)) (symmetricLaws.moveFirstFactor sectors unitorLaws i b
          m) := by
  let v := repHSProjector cylinders sectors i
  let w := symmetricLaws.powerHSProjector sectors i b
  let x := symmetricLaws.powerHSProjector sectors i m
  let a := symmetricLaws.powerAppend sectors unitorLaws i b m
  let c : symmetricLaws.prod (symmetricLaws.powerObj sectors i b) (symmetricLaws.prod (sectors.rep i)
    (symmetricLaws.powerObj sectors i m)) ≅
      symmetricLaws.powerObj sectors i ((m + 1) + b) := symmetricLaws.powerAppend sectors unitorLaws i b (m + 1)
  let e := symmetricLaws.assocIso v w x
  let e' := symmetricLaws.assocIso v w (symmetricLaws.prodHSProjector v x)
  have map_comp {A B C : ProjectorImage bordisms partitionFunction traceFolds} (f : A ⟶ B) (g : B ⟶ C) :
      symmetricLaws.tensorMap (𝟙 (sectors.rep i)) (f ≫ g) =
        symmetricLaws.tensorMap (𝟙 (sectors.rep i)) f ≫ symmetricLaws.tensorMap (𝟙 (sectors.rep i)) g := by
    simp only [tensorMap, ← TensorData.PartialComposition.tensorHom_comp, Category.id_comp]
  have he : symmetricLaws.tensorMap (𝟙 (sectors.rep i)) e.inv ≫
      symmetricLaws.tensorMap (𝟙 (sectors.rep i)) e.hom = 𝟙 _ := by
    rw [← map_comp, Iso.inv_hom_id]
    exact TensorData.PartialComposition.tensorHom_id _ _ _ _ _ _ _
  change
    symmetricLaws.tensorMap (𝟙 (sectors.rep i)) (symmetricLaws.tensorMap (𝟙 (sectors.rep i)) a.inv ≫ e.inv) ≫
        (symmetricLaws.headSwap v (symmetricLaws.prodHSProjector v w) x).hom ≫
          (e'.hom ≫ symmetricLaws.tensorMap (𝟙 (sectors.rep i)) c.hom) =
      (symmetricLaws.headSwap v v (symmetricLaws.powerHSProjector sectors i (m + b))).hom ≫
        symmetricLaws.tensorMap (𝟙 (sectors.rep i))
          (symmetricLaws.tensorMap (𝟙 (sectors.rep i)) a.inv ≫ (symmetricLaws.headSwap v w x).hom ≫ c.hom)
  rw [symmetricLaws.headSwap_split_right x v w v unitorLaws h hi, map_comp]
  simp only [e', Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (symmetricLaws.tensorMap (𝟙 (sectors.rep i)) e.inv), he, Category.id_comp]
  rw [← Category.assoc (symmetricLaws.tensorMap (𝟙 (sectors.rep i)) (symmetricLaws.tensorMap (𝟙
    (sectors.rep i)) a.inv)),
    symmetricLaws.headSwap_natural v v (symmetricLaws.powerHSProjector sectors i (m + b))
      (symmetricLaws.prodHSProjector w x) a.inv]
  simp only [map_comp, Category.assoc]

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
