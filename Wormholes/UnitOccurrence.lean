module

public import Wormholes.FusionMatrices

/-!
# The unique occurrence in a unit tensor product

Both unit matrices are unitary matrices with one column. Their row types
therefore have exactly one element, and every entry has norm one. Schur
vanishing for distinct labels identifies the occurrence with the original
simple label. No choices of tensorators or QFT realizations are needed.
-/

@[expose] public noncomputable section

open scoped Classical

namespace Wormholes

local instance unitOccurrenceDecidableEq : DecidableEq Unit := Classical.decEq Unit

/-- A unitary matrix with one column has exactly one row and norm-one entries. -/
theorem singleColumn_unitary {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I Unit ℂ) (hcol : M.conjTranspose * M = 1)
    (hrow : M * M.conjTranspose = 1) :
    Nonempty I ∧ Subsingleton I ∧ ∀ p, ‖M p ()‖ = 1 := by
  classical
  have hdiag (p : I) : M p () * star (M p ()) = 1 := by
    have h := congrFun (congrFun hrow p) p
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_unique,
      Matrix.one_apply_eq] using h
  have hne (p : I) : M p () ≠ 0 := by
    intro hzero
    have h := hdiag p
    rw [hzero, zero_mul] at h
    exact zero_ne_one h
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    let : IsEmpty I := ⟨fun p => h ⟨p⟩⟩
    have h := congrFun (congrFun hcol ()) ()
    have hz : (0 : ℂ) = 1 := by
      simpa only [Matrix.mul_apply, Finset.univ_eq_empty, Finset.sum_empty,
        Matrix.one_apply_eq] using h
    exact zero_ne_one hz
  · refine ⟨fun p q => ?_⟩
    by_contra hpq
    have h := congrFun (congrFun hrow p) q
    have hz : M p () * star (M q ()) = 0 := by
      simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_unique,
        Matrix.one_apply_ne hpq] using h
    exact mul_ne_zero (hne p) (star_ne_zero.mpr (hne q)) hz
  · intro p
    have hn := congrArg norm (hdiag p)
    simp only [norm_mul, norm_star, norm_one] at hn
    nlinarith [norm_nonneg (M p ())]

namespace TracePairingData.BoundaryOps.SymmetricLaws

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws) (sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds)
  (unitorLaws : boundaryOps.UnitorLaws)

include unitorLaws in
/-- The left unit product has exactly one occurrence. This is explicit data
so that the source unitor laws do not become an implicit typeclass argument. -/
@[instance_reducible]
def unitLPiecesUnique (i : sectors.Index) : Unique (symmetricLaws.FusionBasisIndex sectors (sectors.unitIndex
    spatial) i) where
  default := Classical.choice
    (singleColumn_unitary (symmetricLaws.unitLMatrix sectors unitorLaws i)
      (symmetricLaws.unitLMatrix_unitary sectors unitorLaws i).1
      (symmetricLaws.unitLMatrix_unitary sectors unitorLaws i).2).1
  uniq p := (singleColumn_unitary (symmetricLaws.unitLMatrix sectors unitorLaws i)
    (symmetricLaws.unitLMatrix_unitary sectors unitorLaws i).1
    (symmetricLaws.unitLMatrix_unitary sectors unitorLaws i).2).2.1.elim p _

include unitorLaws in
/-- The right unit product has exactly one occurrence. -/
@[instance_reducible]
def unitRPiecesUnique (i : sectors.Index) : Unique (symmetricLaws.FusionBasisIndex sectors i
    (sectors.unitIndex spatial)) where
  default := Classical.choice
    (singleColumn_unitary (symmetricLaws.unitRMatrix sectors unitorLaws i)
      (symmetricLaws.unitRMatrix_unitary sectors unitorLaws i).1
      (symmetricLaws.unitRMatrix_unitary sectors unitorLaws i).2).1
  uniq p := (singleColumn_unitary (symmetricLaws.unitRMatrix sectors unitorLaws i)
    (symmetricLaws.unitRMatrix_unitary sectors unitorLaws i).1
    (symmetricLaws.unitRMatrix_unitary sectors unitorLaws i).2).2.1.elim p _

include unitorLaws in
theorem unitLPieces_card (i : sectors.Index) : Fintype.card (symmetricLaws.FusionBasisIndex sectors
    (sectors.unitIndex spatial) i) = 1 := by
  let := symmetricLaws.unitLPiecesUnique sectors unitorLaws i
  exact Fintype.card_unique

include unitorLaws in
theorem unitRPieces_card (i : sectors.Index) : Fintype.card (symmetricLaws.FusionBasisIndex sectors i
    (sectors.unitIndex spatial)) = 1 := by
  let := symmetricLaws.unitRPiecesUnique sectors unitorLaws i
  exact Fintype.card_unique

/-- The coefficient of the left unit identification is a unit scalar. -/
theorem unitLMatrix_norm (i : sectors.Index) (p : symmetricLaws.FusionBasisIndex sectors (sectors.unitIndex
    spatial) i) :
    ‖symmetricLaws.unitLMatrix sectors unitorLaws i p ()‖ = 1 :=
  (singleColumn_unitary (symmetricLaws.unitLMatrix sectors unitorLaws i)
    (symmetricLaws.unitLMatrix_unitary sectors unitorLaws i).1
    (symmetricLaws.unitLMatrix_unitary sectors unitorLaws i).2).2.2 p

/-- The coefficient of the right unit identification is a unit scalar. -/
theorem unitRMatrix_norm (i : sectors.Index) (p : symmetricLaws.FusionBasisIndex sectors i (sectors.unitIndex
    spatial)) :
    ‖symmetricLaws.unitRMatrix sectors unitorLaws i p ()‖ = 1 :=
  (singleColumn_unitary (symmetricLaws.unitRMatrix sectors unitorLaws i)
    (symmetricLaws.unitRMatrix_unitary sectors unitorLaws i).1
    (symmetricLaws.unitRMatrix_unitary sectors unitorLaws i).2).2.2 p

include unitorLaws in
/-- Every occurrence in a left unit product has the original simple label. -/
theorem unitL_label (i : sectors.Index) (p : symmetricLaws.FusionBasisIndex sectors (sectors.unitIndex
    spatial) i) :
    symmetricLaws.outputSector sectors (sectors.unitIndex spatial) i p = i := by
  by_contra h
  have hz : symmetricLaws.unitLMatrix sectors unitorLaws i p () = 0 := sectors.scalar_ne cylinders (Ne.symm h) _
  have hn := symmetricLaws.unitLMatrix_norm sectors unitorLaws i p
  rw [hz, norm_zero] at hn
  exact zero_ne_one hn

include unitorLaws in
/-- Every occurrence in a right unit product has the original simple label. -/
theorem unitR_label (i : sectors.Index) (p : symmetricLaws.FusionBasisIndex sectors i (sectors.unitIndex
    spatial)) :
    symmetricLaws.outputSector sectors i (sectors.unitIndex spatial) p = i := by
  by_contra h
  have hz : symmetricLaws.unitRMatrix sectors unitorLaws i p () = 0 := sectors.scalar_ne cylinders (Ne.symm h) _
  have hn := symmetricLaws.unitRMatrix_norm sectors unitorLaws i p
  rw [hz, norm_zero] at hn
  exact zero_ne_one hn

end TracePairingData.BoundaryOps.SymmetricLaws
end Wormholes
