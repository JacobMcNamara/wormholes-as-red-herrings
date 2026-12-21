module

public import Wormholes.BUImageSums
public import Wormholes.BUUnitaryTransport

/-!
# The comparison of the two completions on morphisms

The inverse acts by transport through the chosen unitary comparisons.
This is an isometric, complex-linear and adjoint-preserving operation on
the underlying hom spaces. Both directions are weak-star continuous.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe t u v q r
variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData.{u,v,q} Closed Obj} {bordisms : TracePairingData.{u,v,q,r} reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y : CBU.{max v r t} bordisms partitionFunction traceFolds} (cylinders : bordisms.CylinderSemigroup)

set_option maxHeartbeats 1000000

def imageHomIsometry (X Y : CBU.{max v r t} bordisms partitionFunction traceFolds) :
    (X ⟶ Y) ≃ₗᵢ[ℂ] ((imageFamily.{t} cylinders X).realize ⟶ (imageFamily.{t} cylinders Y).realize) :=
  homTransportIsometry (imageComparison.{t} cylinders X) (imageComparison.{t} cylinders Y)
    (imageComparison_unitary.{t} cylinders X) (imageComparison_unitary.{t} cylinders Y)

theorem imageHomIsometry_dagger (f : X ⟶ Y) :
    dagger (imageHomIsometry.{t} cylinders X Y f) = imageHomIsometry.{t} cylinders Y X (dagger f) :=
  dagger_homTransport _ _ (imageComparison_unitary.{t} cylinders X) (imageComparison_unitary.{t} cylinders Y) f

def imageHomWeak (X Y : CBU.{max v r t} bordisms partitionFunction traceFolds) :
    WeakDual ℂ (Predual X Y) ≃ₜ WeakDual ℂ
      (Predual (imageFamily.{t} cylinders X).realize (imageFamily.{t} cylinders Y).realize) :=
  weakHomTransport (imageComparison.{t} cylinders X) (imageComparison.{t} cylinders Y)

theorem imageHomWeak_apply (f : X ⟶ Y) :
    imageHomWeak.{t} cylinders X Y (weak f) = weak (imageHomIsometry.{t} cylinders X Y f) :=
  weakHomTransport_weak (imageComparison.{t} cylinders X) (imageComparison.{t} cylinders Y) f

theorem completionEquivalence_inverse_map (f : X ⟶ Y) :
    ((completionEquivalence.{t} cylinders).inverse.map f).hom = imageHomIsometry.{t} cylinders X Y f := rfl

end Wormholes.TracePairingData.CBU
