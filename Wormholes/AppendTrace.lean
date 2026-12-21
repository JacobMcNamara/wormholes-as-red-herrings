module

public import Wormholes.PowerAppend
public import Wormholes.LeftTraceProduct
public import Wormholes.PartialTraceLaws

/-!
# Closing a leading block of a tensor power

After splitting off a block with the append isomorphisms, its left trace
can be evaluated one letter at a time. The remaining source and target
powers may have different degrees.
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

/-- Close the common leading `n` letters of a supported arrow between powers. -/
def appendTrace (n m l : ℕ)
    (f : symmetricLaws.powerObj sectors i (l + n) ⟶ symmetricLaws.powerObj sectors i (m + n)) :
    symmetricLaws.powerObj sectors i l ⟶ symmetricLaws.powerObj sectors i m :=
  symmetricLaws.leftTrace (symmetricLaws.powerHSProjector sectors i l)
    (symmetricLaws.powerHSProjector sectors i m) (symmetricLaws.powerHSProjector sectors i n)
    ((symmetricLaws.powerAppend sectors unitorLaws i n l).hom ≫ f ≫
      (symmetricLaws.powerAppend sectors unitorLaws i n m).inv)

@[simp] theorem appendTrace_zero (m l : ℕ) (f : symmetricLaws.powerObj sectors i l ⟶ symmetricLaws.powerObj sectors i m) :
    symmetricLaws.appendTrace sectors unitorLaws i 0 m l f = f := by
  refine (symmetricLaws.leftTrace_empty (symmetricLaws.powerHSProjector sectors i l)
    (symmetricLaws.powerHSProjector sectors i m) unitorLaws
    ((symmetricLaws.unitLIso (symmetricLaws.powerHSProjector sectors i l) unitorLaws).inv ≫ f ≫
      (symmetricLaws.unitLIso (symmetricLaws.powerHSProjector sectors i m) unitorLaws).hom)).trans ?_
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

theorem appendTrace_succ (n m l : ℕ)
    (f : symmetricLaws.powerObj sectors i (l + (n + 1)) ⟶ symmetricLaws.powerObj sectors i (m + (n + 1))) :
    symmetricLaws.appendTrace sectors unitorLaws i (n + 1) m l f =
      symmetricLaws.appendTrace sectors unitorLaws i n m l
        (symmetricLaws.leftTrace (symmetricLaws.powerHSProjector sectors i (l + n))
          (symmetricLaws.powerHSProjector sectors i (m + n))
          ((sectors.rep i).hsProjector cylinders (sectors.minimal i)) f) := by
  let g : symmetricLaws.prod (sectors.rep i) (symmetricLaws.powerObj sectors i (l + n)) ⟶
      symmetricLaws.prod (sectors.rep i) (symmetricLaws.powerObj sectors i (m + n)) := f
  refine (symmetricLaws.leftTrace_prod (symmetricLaws.powerHSProjector sectors i l)
    (symmetricLaws.powerHSProjector sectors i m)
    (repHSProjector cylinders sectors i) (symmetricLaws.powerHSProjector sectors i n)
    (((symmetricLaws.assocIso (repHSProjector cylinders sectors i) (symmetricLaws.powerHSProjector sectors i n)
      (symmetricLaws.powerHSProjector sectors i l)).hom ≫
      symmetricLaws.tensorMap (𝟙 (sectors.rep i)) (symmetricLaws.powerAppend sectors unitorLaws i n l).hom) ≫ g ≫
      symmetricLaws.tensorMap (𝟙 (sectors.rep i)) (symmetricLaws.powerAppend sectors unitorLaws i n m).inv ≫
      (symmetricLaws.assocIso (repHSProjector cylinders sectors i) (symmetricLaws.powerHSProjector sectors i n)
        (symmetricLaws.powerHSProjector sectors i m)).inv)).trans ?_
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  exact congrArg (symmetricLaws.leftTrace (symmetricLaws.powerHSProjector sectors i l)
    (symmetricLaws.powerHSProjector sectors i m)
    (symmetricLaws.powerHSProjector sectors i n)) (symmetricLaws.leftTrace_natural
      (symmetricLaws.powerHSProjector sectors i (l + n)) (symmetricLaws.powerHSProjector sectors i (m + n))
        (repHSProjector cylinders sectors i)
      (symmetricLaws.prodHSProjector (symmetricLaws.powerHSProjector sectors i n)
        (symmetricLaws.powerHSProjector sectors i l))
      (symmetricLaws.prodHSProjector (symmetricLaws.powerHSProjector sectors i n)
        (symmetricLaws.powerHSProjector sectors i m))
      (symmetricLaws.powerAppend sectors unitorLaws i n l).hom f (symmetricLaws.powerAppend sectors unitorLaws
        i n m).inv)

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
