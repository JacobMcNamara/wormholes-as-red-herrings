module

public import Wormholes.BUExtendedFunctor
public import Wormholes.BUBlockLimit
public import Wormholes.BUTransportNormal

/-!
# Normality of the extended space functor

Every vector functional is a norm-summable sum of weak-star continuous
sector coefficients. Closure in the operator dual then covers all
ultraweak functionals. No restriction to a norm ball is needed.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 50000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y V : CBU.{w} bordisms partitionFunction traceFolds} (sectors : SectorRepresentatives bordisms
    partitionFunction traceFolds) (cylinders : bordisms.CylinderSemigroup)

private def sectorAction (i : sectors.Index) :
    (X ⟶ Y) →L[ℂ] (sectorHilbert sectors cylinders i X →L[ℂ] sectorHilbert sectors cylinders i Y) :=
  ({ toFun := sectorMap sectors cylinders i
     map_add' := sectorMap_add sectors cylinders i
     map_smul' := sectorMap_smul sectors cylinders i } :
      (X ⟶ Y) →ₗ[ℂ] (sectorHilbert sectors cylinders i X →L[ℂ] sectorHilbert sectors cylinders i Y)).mkContinuous
    1 (fun f => (sectorMap_norm_le sectors cylinders i f).trans_eq (one_mul _).symm)

theorem continuous_extendedCoeff (x : extendedSpace sectors cylinders X)
    (y : extendedSpace sectors cylinders Y) :
    Continuous fun φ : WeakDual ℂ (Predual X Y) =>
      inner ℂ y (extendedMap sectors cylinders (fromWeak φ) x) :=
  continuous_sum_through_dual (homDual X Y) fromWeak (fun _ => rfl)
    (X := fun d : sectors.SectorFiberIndex cylinders => sectorHilbert sectors cylinders d.1 X)
    (Y := fun d : sectors.SectorFiberIndex cylinders => sectorHilbert sectors cylinders d.1 Y)
    (fun d => sectorAction sectors cylinders d.1) (fun d => sectorMap_norm_le sectors cylinders d.1)
    (fun d => continuous_blockCoeff sectors cylinders d.1) (extendedMap sectors cylinders)
    (fun f x d => extendedMap_apply sectors cylinders f x d) x y

attribute [local irreducible] extendedMap operatorFunctionals

set_option maxHeartbeats 145000 in
theorem extendedMap_normal
    (ψ : operatorFunctionals (extendedSpace sectors cylinders X) (extendedSpace sectors cylinders Y)) :
    Continuous fun φ : WeakDual ℂ (Predual X Y) => ψ.val (extendedMap sectors cylinders (fromWeak φ)) :=
  continuous_operator_through_dual (X := extendedSpace sectors cylinders X)
    (Y := extendedSpace sectors cylinders Y)
    (homDual X Y) fromWeak (fun _ => rfl)
    (extendedHom sectors cylinders X Y) (extendedMap sectors cylinders) (fun _ => rfl)
    (continuous_extendedCoeff sectors cylinders) ψ

open Filter Topology

theorem tendsto_extendedMap {α : Type*} {ℓ : Filter α} {g : α → (X ⟶ Y)} {f : X ⟶ Y}
    (h : Tendsto (fun a => weak (g a)) ℓ (𝓝 (weak f)))
    (ψ : operatorFunctionals (extendedSpace sectors cylinders X) (extendedSpace sectors cylinders Y)) :
    Tendsto (fun a => ψ.val (extendedMap sectors cylinders (g a))) ℓ (𝓝 (ψ.val (extendedMap sectors cylinders
      f))) := by
  simpa only [Function.comp_def, fromWeak_weak] using
    (extendedMap_normal sectors cylinders ψ).continuousAt.tendsto.comp h

end Wormholes.TracePairingData.CBU
