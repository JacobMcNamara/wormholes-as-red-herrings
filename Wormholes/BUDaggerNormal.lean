module

public import Wormholes.BUNormal
public import Wormholes.OperatorDagger

/-!
# Weak-star continuity of the dagger on the baby universe category
-/

@[expose] public noncomputable section

open CategoryTheory
open Wormholes.OperatorPredual

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y : CBU.{w} bordisms partitionFunction traceFolds}

/-- The dagger as a conjugate-linear isometry. -/
def daggerIsometry (X Y : CBU.{w} bordisms partitionFunction traceFolds) : (X ⟶ Y) ≃ₗᵢ⋆[ℂ] (Y ⟶ X) where
  toLinearEquiv := daggerEquiv X Y
  norm_map' := dagger_norm

theorem normal_dagger {T : Type*} [TopologicalSpace T] {f : T → (X ⟶ Y)}
    (hf : Continuous fun t => weak (f t)) :
    Continuous fun t => weak (dagger (f t)) :=
  continuous_evaluate_dagger (operatorSpace X Y) (operatorSpace Y X)
    (matrixEquiv X Y) (matrixEquiv Y X)
    (daggerIsometry X Y).toLinearIsometry.toContinuousLinearMap
    (fun _ _ => rfl) (u := f) hf

theorem continuous_weak_dagger (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    Continuous (fun φ : WeakDual ℂ (Predual X Y) => weak (dagger (fromWeak φ))) :=
  normal_dagger (f := fun φ => fromWeak φ) (by simp only [weak_fromWeak]; exact continuous_id)

end Wormholes.TracePairingData.CBU
