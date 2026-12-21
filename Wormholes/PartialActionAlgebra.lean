module

public import Wormholes.PartialActions

/-!
# Algebra of the two partial actions

At each incoming boundary the partial action is a unitary transport of one
entry of the multiplier family. The transport preserves the operator norm,
adjoint, identity, composition, addition and complex scalar multiplication.
These formulas hold for all families before imposing the commutant condition.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.TensorData.PartialComposition
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {disjointUnion :
    bordisms.TensorData}
  {A B E : Obj} (L : disjointUnion.PartialComposition) (partitionFunction : PartitionFunction reflection)

theorem legL_adjoint (leftFamily₁ : bordisms.LeftFamily partitionFunction A B) (C : Obj) :
    L.legL partitionFunction (leftFamilyAdjoint partitionFunction leftFamily₁) C =
      leftFamilyAdjoint partitionFunction (L.legL partitionFunction leftFamily₁ C) := by
  funext X
  simp only [legL, leftFamilyAdjoint, ContinuousLinearMap.adjoint_comp,
    LinearIsometryEquiv.adjoint_eq_symm, LinearIsometryEquiv.symm_symm,
    ContinuousLinearMap.comp_assoc]

theorem legL_comp (leftFamily₁ : bordisms.LeftFamily partitionFunction A B) (leftFamily₂ :
    bordisms.LeftFamily partitionFunction B E) (C : Obj) :
    L.legL partitionFunction (fun X => (leftFamily₂ X).comp (leftFamily₁ X)) C =
      fun X => (L.legL partitionFunction leftFamily₂ C X).comp (L.legL partitionFunction leftFamily₁ C X) := by
  funext X
  ext x
  simp only [legL_apply, ContinuousLinearMap.comp_apply, LinearIsometryEquiv.apply_symm_apply]

theorem legL_id (A C : Obj) :
    L.legL partitionFunction (fun X => ContinuousLinearMap.id ℂ (bordisms.HSHom partitionFunction X A)) C =
      fun X => ContinuousLinearMap.id ℂ (bordisms.HSHom partitionFunction X (disjointUnion.obj A C)) := by
  funext X
  ext x
  simp only [legL_apply, ContinuousLinearMap.id_apply, LinearIsometryEquiv.symm_apply_apply]

theorem legL_zero (A B C : Obj) :
    L.legL partitionFunction (0 : bordisms.LeftFamily partitionFunction A B) C = 0 := by
  funext X
  ext x
  simp [legL_apply]

theorem legL_add (leftFamily₁ leftFamily₂ : bordisms.LeftFamily partitionFunction A B) (C : Obj) :
    L.legL partitionFunction (leftFamily₁ + leftFamily₂) C = L.legL partitionFunction leftFamily₁ C +
      L.legL partitionFunction leftFamily₂ C := by
  funext X
  ext x
  simp only [legL_apply, Pi.add_apply, add_apply, map_add]

theorem legL_smul (a : ℂ) (leftFamily₁ : bordisms.LeftFamily partitionFunction A B) (C : Obj) :
    L.legL partitionFunction (a • leftFamily₁) C = a • L.legL partitionFunction leftFamily₁ C := by
  funext X
  ext x
  simp only [legL_apply, Pi.smul_apply, smul_apply, map_smul]

theorem legL_norm_eq (leftFamily₁ : bordisms.LeftFamily partitionFunction A B) (C X : Obj) :
    ‖L.legL partitionFunction leftFamily₁ C X‖ = ‖leftFamily₁ (L.inputWithRightDual X C)‖ := by
  apply le_antisymm (L.legL_norm partitionFunction leftFamily₁ C X)
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  simpa only [legL_apply, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.norm_map] using
    (L.legL partitionFunction leftFamily₁ C X).le_opNorm ((L.rightOutputUnitary partitionFunction X A C).symm x)

theorem legR_adjoint (leftFamily₁ : bordisms.LeftFamily partitionFunction A B) (C : Obj) :
    L.legR partitionFunction (leftFamilyAdjoint partitionFunction leftFamily₁) C =
      leftFamilyAdjoint partitionFunction (L.legR partitionFunction leftFamily₁ C) := by
  funext X
  simp only [legR, leftFamilyAdjoint, ContinuousLinearMap.adjoint_comp,
    LinearIsometryEquiv.adjoint_eq_symm, LinearIsometryEquiv.symm_symm,
    ContinuousLinearMap.comp_assoc]

theorem legR_comp (leftFamily₁ : bordisms.LeftFamily partitionFunction A B) (leftFamily₂ :
    bordisms.LeftFamily partitionFunction B E) (C : Obj) :
    L.legR partitionFunction (fun X => (leftFamily₂ X).comp (leftFamily₁ X)) C =
      fun X => (L.legR partitionFunction leftFamily₂ C X).comp (L.legR partitionFunction leftFamily₁ C X) := by
  funext X
  ext x
  simp only [legR_apply, ContinuousLinearMap.comp_apply, LinearIsometryEquiv.apply_symm_apply]

theorem legR_id (A C : Obj) :
    L.legR partitionFunction (fun X => ContinuousLinearMap.id ℂ (bordisms.HSHom partitionFunction X A)) C =
      fun X => ContinuousLinearMap.id ℂ (bordisms.HSHom partitionFunction X (disjointUnion.obj C A)) := by
  funext X
  ext x
  simp only [legR_apply, ContinuousLinearMap.id_apply, LinearIsometryEquiv.symm_apply_apply]

theorem legR_zero (A B C : Obj) :
    L.legR partitionFunction (0 : bordisms.LeftFamily partitionFunction A B) C = 0 := by
  funext X
  ext x
  simp [legR_apply]

theorem legR_add (leftFamily₁ leftFamily₂ : bordisms.LeftFamily partitionFunction A B) (C : Obj) :
    L.legR partitionFunction (leftFamily₁ + leftFamily₂) C = L.legR partitionFunction leftFamily₁ C +
      L.legR partitionFunction leftFamily₂ C := by
  funext X
  ext x
  simp only [legR_apply, Pi.add_apply, add_apply, map_add]

theorem legR_smul (a : ℂ) (leftFamily₁ : bordisms.LeftFamily partitionFunction A B) (C : Obj) :
    L.legR partitionFunction (a • leftFamily₁) C = a • L.legR partitionFunction leftFamily₁ C := by
  funext X
  ext x
  simp only [legR_apply, Pi.smul_apply, smul_apply, map_smul]

theorem legR_norm_eq (leftFamily₁ : bordisms.LeftFamily partitionFunction A B) (C X : Obj) :
    ‖L.legR partitionFunction leftFamily₁ C X‖ = ‖leftFamily₁ (L.inputWithLeftDual X C)‖ := by
  apply le_antisymm (L.legR_norm partitionFunction leftFamily₁ C X)
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  simpa only [legR_apply, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.norm_map] using
    (L.legR partitionFunction leftFamily₁ C X).le_opNorm ((L.leftOutputUnitary partitionFunction X C A).symm x)

end Wormholes.TracePairingData.TensorData.PartialComposition
