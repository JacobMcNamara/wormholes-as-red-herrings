module

public import Wormholes.BUPostDoubleAction
public import Wormholes.BUExchangeBoundaryAction

/-!
# The actions of the two pivotal structures

For a Hermitian structure ρ_A, the exchange formula identifies
the action of (ρ_{Ā}^∨)⁻¹ ∘ ρ_A with the action of θ_A followed
by the identification with Ā̄. We test on cylinders and pass
to 𝒞_BU. The symmetric pivotal comparison is induced by this
composite of the ρ maps. For the dagger pivotal comparison
compose once more with θ_A. These are equalities of actions.
-/

@[expose] public noncomputable section

open CategoryTheory
open Wormholes.TracePairingData Wormholes.TracePairingData.CBU

namespace Wormholes.Bordisms.HermitianStructure

universe w u v r a i

set_option maxHeartbeats 49000

variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]
  {bordisms : Bordisms.{u,v,r} Closed Obj} {cylinders : bordisms.Cylinders}
  [TopologicalSpace Closed] {ht : cylinders.Thermal} {conjugation : Conjugation cylinders}
  {boundaryOps : BoundaryOps.{i} (cylinders.ketBordisms ht conjugation)}
  {boundaryGeometry : boundaryOps.BoundaryGeometry.{a}} (hermitianStructure :
    HermitianStructure boundaryGeometry) (Y : Diagrams boundaryGeometry) {partitionFunction :
    PartitionFunction bordisms.reflection}

local notation "symmetricLaws" => Y.laws
local notation "𝔉" => Y.laws.toGluingIdentities.presentation.traceFolds

local notation "pᵍ" => Y.laws.ketBoundaryIsos.postArrow partitionFunction Y.laws.glue 𝔉

include Y in
private theorem on_cylinders (partitionFunction : PartitionFunction bordisms.reflection) (A : Obj)
    (t : ℝ) (hp : 0 < t) :
    bordisms.tracePairingData.ket partitionFunction (boundaryOps.post (boundaryOps.comp (boundaryOps.double A)
      (boundaryOps.twist A)) (cylinders.cyl A t)) =
      bordisms.tracePairingData.ket partitionFunction (boundaryOps.post (hermitianStructure.inverseDualCompRho
        A) (cylinders.cyl A t)) := by
  rw [cylinders.cyl_pos A t hp]
  exact congrArg (bordisms.tracePairingData.ket partitionFunction)
    ((hermitianStructure.exchange_iff_post_twisted_double_at A _).mp (Y.exchange A _))

theorem symmetric_double_action (sectors : SectorRepresentatives bordisms.tracePairingData partitionFunction 𝔉)
    (A : Obj) :
    (symmetricBarComponent symmetricLaws boundaryGeometry sectors
      (CBU.embedding.{w}.obj (⟨A⟩ : CBUvN bordisms.tracePairingData partitionFunction 𝔉))).val =
      BUSum.amplify.{w} (pᵍ (hermitianStructure.inverseDualCompRho A)) :=
  symmetricBarComponent_of_cylinders symmetricLaws boundaryGeometry sectors A (hermitianStructure.inverseDualCompRho A)
    (hermitianStructure.on_cylinders Y partitionFunction A)

theorem dagger_double_action (partitionFunction : PartitionFunction bordisms.reflection) (A : Obj) :
    (geometricBarComponent symmetricLaws boundaryGeometry.unitorLaws
      (CBU.embedding.{w}.obj (⟨A⟩ : CBUvN bordisms.tracePairingData partitionFunction 𝔉))).val =
      BUSum.amplify.{w} (Y.laws.ketBoundaryIsos.postArrow partitionFunction Y.laws.glue 𝔉
        (boundaryOps.comp (hermitianStructure.inverseDualCompRho A) (boundaryOps.twist A))) :=
  geometricBarComponent_of_cylinders symmetricLaws boundaryGeometry A (hermitianStructure.inverseDualCompRho A)
    (hermitianStructure.on_cylinders Y partitionFunction A)

end Wormholes.Bordisms.HermitianStructure
