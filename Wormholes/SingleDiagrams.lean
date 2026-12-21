module

public import Wormholes.DualizePowerPermutation
public import Wormholes.TwoTraced

/-!
# Paired diagrams on a tensor power and a power with one dual input

Both objects have the same excess of positive factors. The space from
the second object to the first contains every possible pairing obtained
by rotating a permutation of the positive factors.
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


variable (twistLaws : boundaryOps.TwistLaws) (i : sectors.Index) (n : ℕ)

open Matrix
open ProjectorImage.TracedAction

variable (resolution₁ : sectors.Resolution (symmetricLaws.powerObj sectors i n)) (resolution₂ :
  sectors.Resolution (symmetricLaws.singleDual sectors i n))

theorem singleSystem :
    TwoActions (E := twoIx (Fin n → Fin (sectors.d cylinders i)) (HeadWord (sectors.d cylinders i) n))
      (C := twoIx (resolution₁.decomposition.Ix cylinders) (resolution₂.decomposition.Ix cylinders))
      (symmetricLaws.wordAction sectors twistLaws i n).mat ((symmetricLaws.tracedPower sectors twistLaws i
        n).matrix cylinders resolution₁)
      ((symmetricLaws.wordAction sectors twistLaws i (n+1)).leftTensor (Fin (sectors.d cylinders i))).mat
      ((symmetricLaws.singleAction sectors twistLaws i n).matrix cylinders resolution₂)
      (symmetricLaws.dualizePermutation sectors twistLaws i n) (bridge cylinders resolution₁ resolution₂
        (symmetricLaws.dualizePowerPermutation sectors i n)) := by
  refine (symmetricLaws.tracedPower sectors twistLaws i n).twoActions (symmetricLaws.singleAction sectors
    twistLaws i n) cylinders resolution₁ resolution₂
    (symmetricLaws.dualizePermutation sectors twistLaws i n) (symmetricLaws.dualizePowerPermutation sectors
      i n) (symmetricLaws.integralSectorDimensions sectors) ?_ ?_ ?_
  · exact fun g k => ⟨_,symmetricLaws.dualizePowerPermutation_left sectors twistLaws i n g k⟩
  · exact fun k h => ⟨_,symmetricLaws.dualizePowerPermutation_right sectors twistLaws i n k h⟩
  · exact symmetricLaws.dualizePowerPermutation_reduce sectors twistLaws i n

abbrev singleDiagrams := (symmetricLaws.singleSystem sectors twistLaws i n resolution₁ resolution₂).diagrams

theorem single_transfer (k : Equiv.Perm (Fin (n+1))) :
    (symmetricLaws.singleDiagrams sectors twistLaws i n resolution₁ resolution₂).transfer false true
      (resolution₂.decomposition.operator cylinders resolution₁.decomposition
        (symmetricLaws.dualizePowerPermutation sectors i n k)) = symmetricLaws.dualizePermutation sectors
        twistLaws i n k :=
  (symmetricLaws.singleSystem sectors twistLaws i n resolution₁ resolution₂).transfer_map k

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
