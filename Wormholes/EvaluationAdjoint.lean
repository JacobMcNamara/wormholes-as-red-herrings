module

public import Wormholes.BUExchangeOuter
public import Wormholes.SwapInverse

/-!
# The adjoint of evaluation for a projector image

Starting from coev_X, exchange X with X̄ and apply the twist as
in (3.28). The resulting morphism ∅ → X̄ ⊔ X is ev_X†. On a simple
object μ this differs from s_{μ,μ̄} ∘ coev_μ by (−1)^{F_μ}.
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
  {X Y V : ProjectorImage bordisms partitionFunction traceFolds} (x : X.HSProjector) (y : Y.HSProjector)
    (v : V.HSProjector)

variable (twistLaws : boundaryOps.TwistLaws)

def evAdjoint : identityProjector partitionFunction traceFolds spatial.empty ⟶ symmetricLaws.prod
    (symmetricLaws.dualObj x) X :=
  symmetricLaws.coev x ≫ symmetricLaws.twistedSwap x (symmetricLaws.dualHSProjector x) twistLaws

theorem twistedSwap_scalar (h : Y.IsMinimal) :
    symmetricLaws.twistedSwap x y twistLaws = symmetricLaws.parityOf twistLaws Y h • (symmetricLaws.swapIso
      x y).hom := by
  rw [twistedSwap, symmetricLaws.twistIso_scalar y twistLaws h]
  unfold tensorMap
  rw [TensorData.PartialComposition.tensorHom_smul_right, TensorData.PartialComposition.tensorHom_id,
    Linear.smul_comp, Category.id_comp]

theorem evAdjoint_scalar (h : X.IsMinimal) :
    symmetricLaws.evAdjoint x twistLaws = symmetricLaws.parityOf twistLaws X h • (symmetricLaws.coev x ≫
      (symmetricLaws.swapIso x (symmetricLaws.dualHSProjector x)).hom) := by
  rw [evAdjoint, symmetricLaws.twistedSwap_scalar _ _ _ (symmetricLaws.dual_sector x h),
    symmetricLaws.dual_parity x twistLaws h,
    Linear.comp_smul]

theorem twistedSwap_dagger :
    symmetricLaws.twistedSwap x y twistLaws ≫ imageDagger partitionFunction traceFolds
      (symmetricLaws.twistedSwap x y twistLaws) =
      𝟙 (symmetricLaws.prod X Y) := by
  have ht : imageDagger partitionFunction traceFolds (symmetricLaws.twistIso y twistLaws).hom =
    (symmetricLaws.twistIso y twistLaws).inv := rfl
  rw [twistedSwap, imageDagger_comp, Category.assoc, ← symmetricLaws.swapIso_unitary,
    Iso.hom_inv_id_assoc]
  unfold tensorMap
  rw [TensorData.PartialComposition.dagger_tensorHom, ← TensorData.PartialComposition.tensorHom_comp,
    imageDagger_id, Category.id_comp, ht, Iso.hom_inv_id, TensorData.PartialComposition.tensorHom_id]

theorem evAdjoint_pairing :
    symmetricLaws.evAdjoint x twistLaws ≫ imageDagger partitionFunction traceFolds (symmetricLaws.evAdjoint
      x twistLaws) =
      ((‖x.ket‖ ^ 2 : ℝ) : ℂ) • 𝟙 (identityProjector partitionFunction traceFolds spatial.empty) := by
  rw [evAdjoint, imageDagger_comp, Category.assoc, ← Category.assoc (symmetricLaws.twistedSwap _ _ _),
    symmetricLaws.twistedSwap_dagger, Category.id_comp, symmetricLaws.coev_pairing]

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
