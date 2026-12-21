module
public import Wormholes.MultiplierLift

/-!
# Algebraic laws of the extension to the double commutant
-/
@[expose] public noncomputable section
open Filter
open scoped Topology
namespace Wormholes.TracePairingData.EuclideanEvolution
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {partitionFunction : PartitionFunction reflection} {cylinders :
    bordisms.CylinderSemigroup}
  {evolution : EuclideanEvolution spatial partitionFunction cylinders} {A B C E : Obj}
  (traceFolds : bordisms.TraceFolds) (K : ∀ A B, evolution.HomKetData A B)


theorem lift_regular (f : bordisms.HSHom partitionFunction B C) :
    lift K (regularL_inBicommutant partitionFunction traceFolds f) = (K B C).action f := by
  apply Eq.symm
  apply lift_unique
  intro g x
  change (K B C).action f (evolution.op g x) = (K B C).action (compose partitionFunction traceFolds B B C f
    (bordisms.ket partitionFunction g)) x
  rw [action_compose traceFolds K, HomKetData.action_ket, ContinuousLinearMap.comp_apply]

theorem lift_bordism (f : bordisms.Hom B C) :
    lift K (regularL_inBicommutant partitionFunction traceFolds (bordisms.ket partitionFunction f)) =
      evolution.op f := by
  rw [lift_regular, HomKetData.action_ket]

theorem lift_id (B : Obj) :
    lift K (inBicommutant_id partitionFunction traceFolds B) = ContinuousLinearMap.id ℂ (evolution.stateSpace
      B) := by
  apply Eq.symm
  apply lift_unique
  intro g x
  simp only [ContinuousLinearMap.id_apply, HomKetData.action_ket]

variable {traceFolds} {leftFamily₁ leftFamily₂ : bordisms.LeftFamily partitionFunction B C}

theorem lift_add (hT : InBicommutant partitionFunction traceFolds leftFamily₁)
    (hU : InBicommutant partitionFunction traceFolds leftFamily₂) :
    lift K (inBicommutant_add partitionFunction traceFolds hT hU) = lift K hT + lift K hU := by
  apply Eq.symm
  apply lift_unique
  intro g x
  simp only [add_apply, Pi.add_apply, map_add, lift_op]

theorem lift_smul (c : ℂ) (hT : InBicommutant partitionFunction traceFolds leftFamily₁) :
    lift K (inBicommutant_smul partitionFunction traceFolds c hT) = c • lift K hT := by
  apply Eq.symm
  apply lift_unique
  intro g x
  simp only [smul_apply, Pi.smul_apply, map_smul, lift_op]

theorem lift_comp {leftFamily₃ : bordisms.LeftFamily partitionFunction C E}
    (hT : InBicommutant partitionFunction traceFolds leftFamily₁) (hV : InBicommutant partitionFunction
    traceFolds leftFamily₃) :
    lift K (inBicommutant_comp partitionFunction traceFolds hT hV) = (lift K hV).comp (lift K hT) := by
  apply Eq.symm
  apply lift_unique
  intro g x
  rw [ContinuousLinearMap.comp_apply, lift_op, lift_action]
  rfl

theorem lift_adjoint (hT : InBicommutant partitionFunction traceFolds leftFamily₁) :
    lift K (inBicommutant_adjoint partitionFunction traceFolds hT) = (lift K hT).adjoint := by
  apply ext_on_op
  intro g y
  apply ext_inner_left ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right]
  have hl := evolution.nondegenerate B x
  apply tendsto_nhds_unique (hl.inner tendsto_const_nhds)
  apply (((lift K hT).continuous.continuousAt.tendsto.comp hl).inner tendsto_const_nhds).congr'
  apply Eventually.of_forall
  intro t
  change inner ℂ (lift K hT (evolution.op (cylinders.cyl B t) x)) (evolution.op g y) = _
  rw [lift_op, lift_op]
  simpa only [HomKetData.action_ket, leftFamilyAdjoint] using
    action_balance traceFolds K hT (bordisms.ket partitionFunction (cylinders.cyl B t))
      (bordisms.ket partitionFunction g) x y

/-- Linearity as a map from the actual regular double-commutant hom space. -/
def liftLinear (traceFolds : bordisms.TraceFolds) (A B : Obj) :
    vNHom partitionFunction traceFolds A B →ₗ[ℂ] (evolution.stateSpace A →L[ℂ] evolution.stateSpace B) where
  toFun leftFamily₁ := lift K (show InBicommutant partitionFunction traceFolds
    leftFamily₁.val from leftFamily₁.property)
  map_add' leftFamily₁ leftFamily₂ := lift_add K (traceFolds := traceFolds) (leftFamily₁ := leftFamily₁.val)
    (leftFamily₂ := leftFamily₂.val) leftFamily₁.property leftFamily₂.property
  map_smul' c leftFamily₁ := lift_smul K c (traceFolds := traceFolds) (leftFamily₁ := leftFamily₁.val) leftFamily₁.property

end Wormholes.TracePairingData.EuclideanEvolution
