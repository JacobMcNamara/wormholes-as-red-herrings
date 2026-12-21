module

public import Wormholes.ExchangeChoice
public import Wormholes.PrescribedExchange
public import Wormholes.SwapUnit
public import Wormholes.UnitOccurrence

/-!
# Prescribing the unit row and recovering the unit column

The flip at two copies of the tensor unit is the identity, so any
unitary chosen for this one block is compatible with exchange.
The other right unit equations follow by swapping the left ones.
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

variable (twistLaws : boundaryOps.TwistLaws)
  (inv : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
    (disjointUnion.obj A B))

theorem exchangeSign_unit (i : sectors.Index) : symmetricLaws.exchangeSign sectors twistLaws
    (sectors.unitIndex spatial) i = 1 := by
  unfold exchangeSign
  rw [symmetricLaws.sign_unit]
  norm_num

theorem inputFlip_unit (x : TensoratorDomain cylinders sectors (sectors.unitIndex spatial)
    (sectors.unitIndex spatial)) :
    symmetricLaws.inputFlip sectors twistLaws (sectors.unitIndex spatial) (sectors.unitIndex spatial) x = x := by
  let I := FiberIndex cylinders sectors (sectors.unitIndex spatial)
  change symmetricLaws.exchangeSign sectors twistLaws (sectors.unitIndex spatial) (sectors.unitIndex spatial) •
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.prodComm I I) x = x
  rw [symmetricLaws.exchangeSign_unit, one_smul]
  ext ⟨a,b⟩
  have hab : a = b := (unitBasis_unique sectors a).trans (unitBasis_unique sectors b).symm
  subst b
  simp [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']

include inv in
theorem exchanges_prescribed (unitTensorators : ∀ i, symmetricLaws.Tensorator sectors (sectors.unitIndex spatial) i) :
    ∃ V, symmetricLaws.Exchanges sectors twistLaws V ∧ ∀ j, V (sectors.unitIndex spatial) j = unitTensorators j := by
  obtain ⟨V, hV⟩ := symmetricLaws.exists_exchanges sectors twistLaws inv
  refine prescribe_exchange_unitaries (TensoratorDomain cylinders sectors)
    (symmetricLaws.TensoratorCodomain sectors) (symmetricLaws.inputFlip sectors twistLaws)
    (symmetricLaws.outputFlip sectors)
    (symmetricLaws.inputFlip_inverse sectors twistLaws) (symmetricLaws.outputFlip_inverse sectors inv) V hV
      (sectors.unitIndex spatial) unitTensorators ?_
  intro x
  rw [symmetricLaws.inputFlip_unit]
  obtain ⟨y, hy⟩ := (V (sectors.unitIndex spatial) (sectors.unitIndex spatial)).surjective (unitTensorators
    (sectors.unitIndex spatial) x)
  rw [← hy, hV, symmetricLaws.inputFlip_unit]

variable (unitorLaws : boundaryOps.UnitorLaws)
  (h : ∀ A, boundaryOps.comp (boundaryOps.swap spatial.empty A) (boundaryOps.unitL A) = boundaryOps.unitR A)

include h in
theorem right_of_left (tensorators : symmetricLaws.TensoratorMatrices sectors)
    (hl : ∀ i p z a, (symmetricLaws.unitLEquation sectors unitorLaws i p z a).Holds tensorators)
    (hs : ∀ i j q z a b, (symmetricLaws.swapEquation sectors twistLaws i j q z a b).Holds tensorators)
    (i : sectors.Index) (q : symmetricLaws.FusionBasisIndex sectors i (sectors.unitIndex spatial))
    (z : FiberIndex cylinders sectors (symmetricLaws.outputSector sectors i (sectors.unitIndex spatial) q))
      (a : FiberIndex cylinders sectors i) :
    (symmetricLaws.unitREquation sectors unitorLaws i q z a).Holds tensorators := by
  rw [symmetricLaws.unitREquation_iff]
  have he := (symmetricLaws.swapEquation_iff sectors twistLaws _ _ q z (unitBasis cylinders sectors spatial)
    a tensorators).mp
    (hs (sectors.unitIndex spatial) i q z (unitBasis cylinders sectors spatial) a)
  rw [symmetricLaws.exchangeSign_unit, one_mul] at he
  have hm : symmetricLaws.unitRMatrix sectors unitorLaws i q () = ∑ p : symmetricLaws.FusionBasisIndex sectors
    (sectors.unitIndex spatial) i,
      symmetricLaws.swapMatrix sectors (sectors.unitIndex spatial) i q p * symmetricLaws.unitLMatrix sectors
        unitorLaws i p () := by
    rw [← symmetricLaws.unitLMatrix_swap sectors unitorLaws h i]
    rfl
  rw [← he, hm]
  have hz (p : symmetricLaws.FusionBasisIndex sectors (sectors.unitIndex spatial) i) :
      z.val < sectors.d cylinders (symmetricLaws.outputSector sectors (sectors.unitIndex spatial) i p) := by
    exact z.isLt.trans_le (congrArg (sectors.d cylinders)
      ((symmetricLaws.unitR_label sectors unitorLaws i q).trans (symmetricLaws.unitL_label sectors unitorLaws
        i p).symm)).le
  have huv (p : symmetricLaws.FusionBasisIndex sectors (sectors.unitIndex spatial) i) :=
    (symmetricLaws.unitLEquation_iff sectors unitorLaws i p ⟨z.val, hz p⟩ a tensorators).mp (hl i p _ a)
  by_cases heq : z.val = a.val
  · rw [ite_eq_left heq]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [dite_eq_left (hz p), huv p, ite_eq_left heq]
  · rw [ite_eq_right heq]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [dite_eq_left (hz p), huv p, ite_eq_right heq, mul_zero]

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
