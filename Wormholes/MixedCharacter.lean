module

public import Wormholes.PowerCharacter
public import Wormholes.ProductCharacter

/-!
# Finite families of projected tensor powers

For each sector in a finite list, take any number of copies. The
external product of the sector permutation actions has the character
of the corresponding graded basis words. This does not require a
choice of intertwiners between different tensor products.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} {A B C : Obj}


open CategoryTheory
open scoped Classical

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
    (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)


variable (twistLaws : boundaryOps.TwistLaws) {J : Type*} [Fintype J] (f : J → sectors.Index) (n : J → ℕ)

theorem mixedCharacter :
    CommonCharacter
      (fun g : ∀ a, Equiv.Perm (Fin (n a)) =>
        piMatrix (fun a => gradedWord (symmetricLaws.sign twistLaws sectors (f a)) (sectors.d cylinders (f a))
          (n a) (g a)))
      (fun g : ∀ a, Equiv.Perm (Fin (n a)) =>
        piMatrix (fun a => symmetricLaws.powerMatrix sectors (f a) (n a) (g a))) :=
  CommonCharacter.pi
    (L := fun a => gradedWord (symmetricLaws.sign twistLaws sectors (f a)) (sectors.d cylinders (f a)) (n a))
    (R := fun a => symmetricLaws.powerMatrix sectors (f a) (n a))
    (fun a => symmetricLaws.powerCharacter sectors twistLaws (f a) (n a))

abbrev mixedTransfer := (symmetricLaws.mixedCharacter sectors twistLaws f n).transfer

theorem mixedTransfer_apply (g : ∀ a, Equiv.Perm (Fin (n a))) :
    symmetricLaws.mixedTransfer sectors twistLaws f n (piMatrix (fun a => symmetricLaws.powerMatrix sectors
      (f a) (n a) (g a))) =
      piMatrix (fun a => gradedWord (symmetricLaws.sign twistLaws sectors (f a)) (sectors.d cylinders (f a))
        (n a) (g a)) :=
  (symmetricLaws.mixedCharacter sectors twistLaws f n).transfer_apply g

theorem mixedTransfer_unital : symmetricLaws.mixedTransfer sectors twistLaws f n 1 = 1 := by
  refine Eq.trans ?_ ((symmetricLaws.mixedCharacter sectors twistLaws f n).transfer_unit.trans ?_)
  · unfold mixedTransfer
    congr!
  · congr!

theorem mixedTransfer_trace (M) :
    (symmetricLaws.mixedTransfer sectors twistLaws f n M).trace = M.trace :=
  (symmetricLaws.mixedCharacter sectors twistLaws f n).transfer_trace M

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
