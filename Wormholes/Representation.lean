module
public import Wormholes.HomRealization
public import Wormholes.MultiplierProduct

/-!
# Realization of completed products and balancing of multipliers

The ket presentation supplies only the matrix coefficients and Hilbert space
data. Its continuous action preserves composition and the adjoint by density.
The resulting balance relation is the key estimate for the extension to
the regular double commutant.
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


theorem action_compose (g : bordisms.HSHom partitionFunction B C) (f : bordisms.HSHom partitionFunction A B) :
    (K A C).action (compose partitionFunction traceFolds A B C g f) =
      ((K B C).action g).comp ((K A B).action f) := by
  ext x
  simp only [ContinuousLinearMap.comp_apply]
  induction g using (bordisms.homKernel partitionFunction B C).induction_ket with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp
  | hadd a b ha hb => simp only [map_add, add_apply, ha, hb]
  | hsmul c a ha => simp only [map_smul, smul_apply, ha]
  | hket g =>
    induction f using (bordisms.homKernel partitionFunction A B).induction_ket with
    | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | hzero => simp
    | hadd a b ha hb => simp only [map_add, add_apply, ha, hb]
    | hsmul c a ha => simp only [map_smul, smul_apply, ha]
    | hket f =>
      change (K A C).action (compose partitionFunction traceFolds A B C (bordisms.ket partitionFunction g)
        (bordisms.ket partitionFunction f)) x =
        (K B C).action (bordisms.ket partitionFunction g) ((K A B).action (bordisms.ket partitionFunction f) x)
      rw [compose_ket, HomKetData.action_ket, HomKetData.action_ket, HomKetData.action_ket,
        evolution.comp, ContinuousLinearMap.comp_apply]

theorem action_dagger (f : bordisms.HSHom partitionFunction A B) :
    (K B A).action (bordisms.dagger partitionFunction f) = ((K A B).action f).adjoint := by
  induction f using (bordisms.homKernel partitionFunction A B).induction_ket with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul c a ha => simp only [map_smul, map_smulₛₗ, ha]
  | hket f =>
    change (K B A).action (bordisms.dagger partitionFunction (bordisms.ket partitionFunction f)) =
      ((K A B).action (bordisms.ket partitionFunction f)).adjoint
    rw [bordisms.dagger_ket, HomKetData.action_ket, HomKetData.action_ket, evolution.adjoint]

theorem action_balance {leftFamily : bordisms.LeftFamily partitionFunction B C}
    (hT : InBicommutant partitionFunction traceFolds leftFamily)
    (f : bordisms.HSHom partitionFunction A B) (g : bordisms.HSHom partitionFunction E C)
      (x : evolution.stateSpace A) (y : evolution.stateSpace E) :
    inner ℂ ((K A C).action (leftFamily A f) x) ((K E C).action g y) =
      inner ℂ ((K A B).action f x) ((K E B).action ((leftFamily E).adjoint g) y) := by
  have hh := congrArg (K E A).action (multiplier_balance partitionFunction traceFolds hT f g)
  rw [action_compose traceFolds K, action_compose traceFolds K, action_dagger K, action_dagger K] at hh
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply, ← hh,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem action_square_le {leftFamily : bordisms.LeftFamily partitionFunction B C}
    (hT : InBicommutant partitionFunction traceFolds leftFamily)
    (f : bordisms.HSHom partitionFunction A B) (x : evolution.stateSpace A) :
    ‖(K A C).action (leftFamily A f) x‖ ^ 2 ≤
      ‖(K A B).action f x‖ * ‖(K A B).action ((leftFamily A).adjoint (leftFamily A f)) x‖ := by
  have H := norm_inner_le_norm (𝕜 := ℂ) ((K A B).action f x)
    ((K A B).action ((leftFamily A).adjoint (leftFamily A f)) x)
  rw [← action_balance traceFolds K hT f (leftFamily A f) x x, inner_self_eq_norm_sq_to_K] at H
  simpa using H

end Wormholes.TracePairingData.EuclideanEvolution
