module

public import Wormholes.TensorPowerContraction
public import Wormholes.TensorBasisTranspose

/-!
# Compatibility at one dual input

The same permutations and scalar factors occur in the ordinary
rectangular matrices and in the corresponding morphisms after partial duality.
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
open scoped Kronecker

abbrev HeadWord (d n : ℕ) := (Fin (n+1) → Fin d) × Fin d

def dualizePermutation (k : Equiv.Perm (Fin (n+1))) :
    Matrix (Fin n → Fin (sectors.d cylinders i)) (HeadWord (sectors.d cylinders i) n) ℂ :=
  dualizeFirstIndex (sectors.d cylinders i) n ((symmetricLaws.wordAction sectors twistLaws i (n+1)).mat k)

def dualizePowerPermutation (k : Equiv.Perm (Fin (n+1))) :
    symmetricLaws.singleDual sectors i n ⟶ symmetricLaws.powerObj sectors i n :=
  symmetricLaws.dualizePowerOutput sectors i n (symmetricLaws.powerAction sectors i (n+1) k).hom

theorem dualizePowerPermutation_left (g : Equiv.Perm (Fin n)) (k : Equiv.Perm (Fin (n+1))) :
    (symmetricLaws.wordAction sectors twistLaws i n).mat g * symmetricLaws.dualizePermutation sectors twistLaws
      i n k =
      symmetricLaws.dualizePermutation sectors twistLaws i n (permTail g * k) ∧
    symmetricLaws.dualizePowerPermutation sectors i n k ≫ (symmetricLaws.powerAction sectors i n g).hom =
      symmetricLaws.dualizePowerPermutation sectors i n (permTail g * k) := by
  constructor
  · unfold dualizePermutation
    rw [dualizeFirstIndex_left, MatrixAction.mul,
      show (symmetricLaws.wordAction sectors twistLaws i (n+1)).mat (permTail g) =
        wordPad (sectors.d cylinders i) n ((symmetricLaws.wordAction sectors twistLaws i n).mat g) from
        gradedWord_tail (symmetricLaws.sign twistLaws sectors i) _ _ g]
  · unfold dualizePowerPermutation
    rw [symmetricLaws.dualizePowerOutput_post, symmetricLaws.powerAction_mul, symmetricLaws.powerAction_tail]
    rfl

theorem dualizePowerPermutation_right (k h : Equiv.Perm (Fin (n+1))) :
    symmetricLaws.dualizePermutation sectors twistLaws i n k * ((symmetricLaws.wordAction sectors twistLaws i
      (n+1)).leftTensor (Fin (sectors.d cylinders i))).mat h =
      symmetricLaws.dualizePermutation sectors twistLaws i n (k*h) ∧
    (symmetricLaws.singleAction sectors twistLaws i n).act h ≫ symmetricLaws.dualizePowerPermutation sectors
      i n k = symmetricLaws.dualizePowerPermutation sectors i n (k*h) := by
  constructor
  · unfold dualizePermutation
    rw [MatrixAction.leftTensor_mat, MatrixAction.mul,
      ← dualizeFirstIndex_right (sectors.d cylinders i) n]
    congr!
  · unfold dualizePowerPermutation
    rw [symmetricLaws.powerAction_mul]
    exact symmetricLaws.dualizePowerOutput_pre sectors i n (symmetricLaws.powerAction sectors i (n+1) h).hom
      (symmetricLaws.powerAction sectors i (n+1) k).hom

theorem dualizePowerPermutation_reduce (k l : Equiv.Perm (Fin (n+1))) :
    ∃ c : ℂ, ∃ g : Equiv.Perm (Fin n),
      symmetricLaws.dualizePermutation sectors twistLaws i n k * (symmetricLaws.dualizePermutation sectors
        twistLaws i n l)ᴴ =
        c • (symmetricLaws.wordAction sectors twistLaws i n).mat g ∧
      imageDagger partitionFunction traceFolds (symmetricLaws.dualizePowerPermutation sectors i n l) ≫
        symmetricLaws.dualizePowerPermutation sectors i n k =
        c • (symmetricLaws.powerAction sectors i n g).hom := by
  obtain ⟨⟨j,g⟩,he⟩ := (Equiv.Perm.decomposeFin (n := n)).symm.surjective (k*l⁻¹)
  refine ⟨if j = 0 then (sectors.d cylinders i : ℂ) else symmetricLaws.sign twistLaws sectors i,g,?_,?_⟩
  · unfold dualizePermutation
    rw [dualizeFirstIndex_partial, MatrixAction.dagger, ← MatrixAction.mul, ← he]
    exact gradedWord_partial (symmetricLaws.sign twistLaws sectors i)
      (symmetricLaws.sign_sq twistLaws sectors i) (sectors.d cylinders i) n j g
  · unfold dualizePowerPermutation
    rw [symmetricLaws.dualizePowerOutput_partial, symmetricLaws.powerAction_adjoint, ← symmetricLaws.powerAction_mul, ← he]
    exact symmetricLaws.powerPartial_permutation sectors twistLaws i n j g

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
