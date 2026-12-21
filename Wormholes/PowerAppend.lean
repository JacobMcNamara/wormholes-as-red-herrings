module

public import Wormholes.PowerProjection
public import Wormholes.TensoratorComponents

/-!
# Appending represented tensor powers

The left unitor supplies the empty case. Repeated associators then
identify the product of two right-associated powers with one power.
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

/-- Append the second power at the empty end of the first power. -/
def powerAppend (unitorLaws : boundaryOps.UnitorLaws) (i : sectors.Index) : (n m : ℕ) →
    symmetricLaws.prod (symmetricLaws.powerObj sectors i n) (symmetricLaws.powerObj sectors i m) ≅
      symmetricLaws.powerObj sectors i (m + n)
  | 0, m => (symmetricLaws.unitLIso (symmetricLaws.powerHSProjector sectors i m) unitorLaws).symm
  | n + 1, m =>
    symmetricLaws.assocIso (repHSProjector cylinders sectors i) (symmetricLaws.powerHSProjector sectors i n)
      (symmetricLaws.powerHSProjector sectors i m) ≪≫
      symmetricLaws.ketBoundaryIsos.partialComposition.tensorIso partitionFunction traceFolds cylinders
        symmetricLaws.coherent.gluing (Iso.refl (sectors.rep i))
        (powerAppend unitorLaws i n m)

variable (unitorLaws : boundaryOps.UnitorLaws) (i : sectors.Index)

@[simp] theorem powerAppend_zero_hom (m : ℕ) :
    (symmetricLaws.powerAppend sectors unitorLaws i 0 m).hom =
      (symmetricLaws.unitLIso (symmetricLaws.powerHSProjector sectors i m) unitorLaws).inv := rfl

@[simp] theorem powerAppend_zero_inv (m : ℕ) :
    (symmetricLaws.powerAppend sectors unitorLaws i 0 m).inv =
      (symmetricLaws.unitLIso (symmetricLaws.powerHSProjector sectors i m) unitorLaws).hom := rfl

theorem powerAppend_succ_hom (n m : ℕ) :
    (symmetricLaws.powerAppend sectors unitorLaws i (n + 1) m).hom =
      (symmetricLaws.assocIso (repHSProjector cylinders sectors i) (symmetricLaws.powerHSProjector sectors i n)
        (symmetricLaws.powerHSProjector sectors i m)).hom ≫
        symmetricLaws.tensorMap (𝟙 (sectors.rep i)) (symmetricLaws.powerAppend sectors unitorLaws i n m).hom :=
          rfl

theorem powerAppend_succ_inv (n m : ℕ) :
    (symmetricLaws.powerAppend sectors unitorLaws i (n + 1) m).inv =
      symmetricLaws.tensorMap (𝟙 (sectors.rep i)) (symmetricLaws.powerAppend sectors unitorLaws i n m).inv ≫
        (symmetricLaws.assocIso (repHSProjector cylinders sectors i) (symmetricLaws.powerHSProjector sectors
          i n) (symmetricLaws.powerHSProjector sectors i m)).inv := rfl

/-- Appending powers is unitary because the unitors, associators, and
tensor products of the constituent isomorphisms are unitary. -/
theorem powerAppend_unitary (n m : ℕ) :
    (symmetricLaws.powerAppend sectors unitorLaws i n m).inv =
      imageDagger partitionFunction traceFolds (symmetricLaws.powerAppend sectors unitorLaws i n m).hom := by
  induction n with
  | zero =>
    change (symmetricLaws.unitLIso (symmetricLaws.powerHSProjector sectors i m) unitorLaws).hom =
      imageDagger partitionFunction traceFolds (symmetricLaws.unitLIso (symmetricLaws.powerHSProjector sectors
        i m) unitorLaws).inv
    rw [symmetricLaws.unitLIso_unitary, imageDagger_invol]
  | succ n ih =>
    let e := symmetricLaws.assocIso (repHSProjector cylinders sectors i)
      (symmetricLaws.powerHSProjector sectors i n) (symmetricLaws.powerHSProjector sectors i m)
    let f := symmetricLaws.ketBoundaryIsos.partialComposition.tensorIso partitionFunction traceFolds cylinders
      symmetricLaws.coherent.gluing (Iso.refl (sectors.rep i))
      (symmetricLaws.powerAppend sectors unitorLaws i n m)
    have hf : f.inv = imageDagger partitionFunction traceFolds f.hom :=
      symmetricLaws.ketBoundaryIsos.partialComposition.tensorIso_unitary partitionFunction traceFolds cylinders
        symmetricLaws.coherent.gluing
        (Iso.refl (sectors.rep i)) (symmetricLaws.powerAppend sectors unitorLaws i n m)
        (imageDagger_id partitionFunction traceFolds (sectors.rep i)).symm ih
    change f.inv ≫ e.inv = imageDagger partitionFunction traceFolds (e.hom ≫ f.hom)
    rw [imageDagger_comp, hf, symmetricLaws.assocIso_unitary]

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
