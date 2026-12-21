module

public import Wormholes.PowerMatrices
public import Wormholes.GradedRegular
public import Wormholes.CharacterTransfer

/-!
# A trace correspondence for every tensor power of a simple sector

On ordinary basis words the exchange has the super sign. On the
projected source the action is induced by the geometric permutation.
The characters agree for every permutation, including the empty word.
This constructs the paired diagram algebra before choosing a QFT.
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

theorem powerCharacter :
    CommonCharacter (gradedWord (symmetricLaws.sign twistLaws sectors i) (sectors.d cylinders i) n)
      (symmetricLaws.powerMatrix sectors i n) where
  one_left := by
    rw [gradedWord_one]
    congr!
  one_right := by
    rw [symmetricLaws.powerMatrix_one]
    congr!
  mul_left := gradedWord_mul _ _ _
  mul_right := symmetricLaws.powerMatrix_mul sectors i n
  star_left := gradedWord_adjoint _ _ _
  star_right := symmetricLaws.powerMatrix_adjoint sectors i n
  trace σ := by
    obtain ⟨a,ha⟩ := minimal_is_hilbertSchmidt partitionFunction traceFolds cylinders (sectors.minimal i)
    exact (symmetricLaws.gradedWord_regular sectors twistLaws i a ha n σ).trans
      (symmetricLaws.powerMatrix_trace sectors i n σ a ha).symm

abbrev powerDiagrams := (symmetricLaws.powerCharacter sectors twistLaws i n).diagrams

/-- A genuine completely positive comparison on the permutation algebras.
The comparison is defined even away from their spans. -/
abbrev powerTransfer := (symmetricLaws.powerCharacter sectors twistLaws i n).transfer

theorem powerTransfer_apply (σ : Equiv.Perm (Fin n)) :
    symmetricLaws.powerTransfer sectors twistLaws i n (symmetricLaws.powerMatrix sectors i n σ) =
      gradedWord (symmetricLaws.sign twistLaws sectors i) (sectors.d cylinders i) n σ :=
  (symmetricLaws.powerCharacter sectors twistLaws i n).transfer_apply σ

theorem powerTransfer_unital : symmetricLaws.powerTransfer sectors twistLaws i n 1 = 1 := by
  have he := symmetricLaws.powerTransfer_apply sectors twistLaws i n 1
  rw [symmetricLaws.powerMatrix_one, gradedWord_one] at he
  exact he

theorem powerTransfer_trace (M : Matrix (symmetricLaws.PowerIx sectors i n)
    (symmetricLaws.PowerIx sectors i n) ℂ) :
    (symmetricLaws.powerTransfer sectors twistLaws i n M).trace = M.trace := by
  exact (symmetricLaws.powerCharacter sectors twistLaws i n).transfer_trace M

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
