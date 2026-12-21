module

public import Wormholes.PowerAppend
public import Wormholes.RestrictedNaturality

/-!
# Maps on appended tensor powers

Conjugating an identity tensored with a map by the append isomorphisms
agrees with recursively tensoring the map by the first identity.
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

/-- The map on the second block, transported to the appended power. -/
def appendMap (unitorLaws : boundaryOps.UnitorLaws) (i : sectors.Index) (n m l : ℕ)
    (f : symmetricLaws.powerObj sectors i l ⟶ symmetricLaws.powerObj sectors i m) :
    symmetricLaws.powerObj sectors i (l + n) ⟶ symmetricLaws.powerObj sectors i (m + n) :=
  (symmetricLaws.powerAppend sectors unitorLaws i n l).inv ≫ symmetricLaws.tensorMap (𝟙 (symmetricLaws.powerObj
    sectors i n)) f ≫
    (symmetricLaws.powerAppend sectors unitorLaws i n m).hom

variable (unitorLaws : boundaryOps.UnitorLaws) (i : sectors.Index)

/-- Appending an empty block leaves the given map unchanged. -/
@[simp] theorem appendMap_zero (m l : ℕ) (f : symmetricLaws.powerObj sectors i l ⟶ symmetricLaws.powerObj sectors i m) :
    symmetricLaws.appendMap sectors unitorLaws i 0 m l f = f := by
  change (symmetricLaws.unitLIso (symmetricLaws.powerHSProjector sectors i l) unitorLaws).hom ≫
    symmetricLaws.ketBoundaryIsos.partialComposition.tensorHom partitionFunction traceFolds cylinders
      symmetricLaws.coherent.gluing
      (𝟙 (identityProjector partitionFunction traceFolds spatial.empty)) f ≫
      (symmetricLaws.unitLIso (symmetricLaws.powerHSProjector sectors i m) unitorLaws).inv = f
  rw [← Category.assoc, ← symmetricLaws.unitLIso_natural, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- Adding one factor on the left tensors the appended map with its identity. -/
theorem appendMap_succ (n m l : ℕ) (f : symmetricLaws.powerObj sectors i l ⟶ symmetricLaws.powerObj sectors
    i m) :
    symmetricLaws.appendMap sectors unitorLaws i (n + 1) m l f =
      symmetricLaws.tensorMap (𝟙 (sectors.rep i)) (symmetricLaws.appendMap sectors unitorLaws i n m l f) := by
  let e := symmetricLaws.assocIso (repHSProjector cylinders sectors i)
    (symmetricLaws.powerHSProjector sectors i n) (symmetricLaws.powerHSProjector sectors i l)
  let e' := symmetricLaws.assocIso (repHSProjector cylinders sectors i)
    (symmetricLaws.powerHSProjector sectors i n) (symmetricLaws.powerHSProjector sectors i m)
  have hn : symmetricLaws.tensorMap (𝟙 (symmetricLaws.prod (sectors.rep i)
    (symmetricLaws.powerObj sectors i n))) f ≫ e'.hom =
      e.hom ≫ symmetricLaws.tensorMap (𝟙 (sectors.rep i)) (symmetricLaws.tensorMap (𝟙 (symmetricLaws.powerObj
        sectors i n)) f) := by
    simpa only [TensorData.PartialComposition.tensorHom_id] using
      symmetricLaws.assocIso_natural (repHSProjector cylinders sectors i)
        (symmetricLaws.powerHSProjector sectors i n) (symmetricLaws.powerHSProjector sectors i l)
        (repHSProjector cylinders sectors i) (symmetricLaws.powerHSProjector sectors i n)
          (symmetricLaws.powerHSProjector sectors i m)
        (𝟙 (sectors.rep i)) (𝟙 (symmetricLaws.powerObj sectors i n)) f
  have hi : e.inv ≫ symmetricLaws.tensorMap (𝟙 (symmetricLaws.prod (sectors.rep i)
    (symmetricLaws.powerObj sectors i n))) f =
      symmetricLaws.tensorMap (𝟙 (sectors.rep i)) (symmetricLaws.tensorMap (𝟙 (symmetricLaws.powerObj sectors
        i n)) f) ≫ e'.inv := by
    apply (cancel_mono e'.hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hn, Iso.inv_hom_id_assoc]
  change
    (symmetricLaws.tensorMap (𝟙 (sectors.rep i)) (symmetricLaws.powerAppend sectors unitorLaws i n l).inv ≫
      e.inv) ≫
        symmetricLaws.tensorMap (𝟙 (symmetricLaws.prod (sectors.rep i) (symmetricLaws.powerObj sectors i n))) f ≫
          (e'.hom ≫ symmetricLaws.tensorMap (𝟙 (sectors.rep i)) (symmetricLaws.powerAppend sectors unitorLaws
            i n m).hom) =
      symmetricLaws.tensorMap (𝟙 (sectors.rep i)) ((symmetricLaws.powerAppend sectors unitorLaws i n l).inv ≫
        symmetricLaws.tensorMap (𝟙 (symmetricLaws.powerObj sectors i n)) f ≫
          (symmetricLaws.powerAppend sectors unitorLaws i n m).hom)
  simp only [Category.assoc]
  rw [← Category.assoc e.inv, hi]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  simp only [tensorMap, ← TensorData.PartialComposition.tensorHom_comp, Category.id_comp]

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
