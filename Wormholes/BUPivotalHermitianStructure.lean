module

public import Wormholes.BUGeometricConjugateTensor
public import Wormholes.BUGeometricDoubleTensor
public import Wormholes.BUPivotalOnSpatialManifolds

/-!
# The pivotal comparisons on manifold objects

The two natural isomorphisms from X to X̄̄ on 𝒞_BU extend the
pivotal comparisons on 𝒞_BU^fd. We compute their components at B.

* `symmetricBarComponent_rho` gives the action of (ρ_{B̄}^∨)⁻¹ ∘ ρ_B,
  hence of θ_B in the Pin⁺ convention.
* `geometricBarComponent_rho` gives the action of the same composite
  after θ_B, hence of θ_B² = 1.

The tensor identities hold also for objects of infinite categorical
dimension. They do not require such objects to admit duals.
-/

@[expose] public noncomputable section

open CategoryTheory
open Wormholes.TracePairingData Wormholes.TracePairingData.CBU

namespace Wormholes.Bordisms.BordismIdentities

universe w u v r a i

set_option maxHeartbeats 49000

variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]
  {bordisms : Bordisms.{u,v,r} Closed Obj} {cylinders : bordisms.Cylinders}
  [TopologicalSpace Closed] {ht : cylinders.Thermal} {conjugation : Conjugation cylinders}
  {boundaryOps : BoundaryOps.{i} (cylinders.ketBordisms ht conjugation)}
  {boundaryGeometry : boundaryOps.BoundaryGeometry.{a}} (L : BordismIdentities boundaryGeometry)
    {partitionFunction : PartitionFunction bordisms.reflection}

local notation "symmetricLaws" => L.diagrams.laws
local notation "𝔉" => L.diagrams.laws.toGluingIdentities.presentation.traceFolds

local notation "μᵍ" => L.conjugation.conjugationTensorator
local notation "hμᵍ" => (fun f g => L.conjugation.monoidal f g)
local notation "pᵍ" => L.diagrams.laws.ketBoundaryIsos.postArrow partitionFunction L.diagrams.laws.glue 𝔉

theorem symmetricBarComponent_rho (sectors : SectorRepresentatives bordisms.tracePairingData partitionFunction
    𝔉) (A : Obj) :
    (symmetricBarComponent symmetricLaws boundaryGeometry sectors
      (CBU.embedding.{w}.obj (⟨A⟩ : CBUvN bordisms.tracePairingData partitionFunction 𝔉))).val =
      BUSum.amplify.{w} (pᵍ (L.hermitianStructure.inverseDualCompRho A)) :=
  symmetricBarComponent_embedding symmetricLaws boundaryGeometry sectors A (L.hermitianStructure.inverseDualCompRho A)
    (L.twice A)

theorem geometricBarComponent_rho (partitionFunction : PartitionFunction bordisms.reflection) (A : Obj) :
    (geometricBarComponent symmetricLaws boundaryGeometry.unitorLaws
      (CBU.embedding.{w}.obj (⟨A⟩ : CBUvN bordisms.tracePairingData partitionFunction 𝔉))).val =
      BUSum.amplify.{w} (L.diagrams.laws.ketBoundaryIsos.postArrow partitionFunction L.diagrams.laws.glue 𝔉
        (boundaryOps.comp (L.hermitianStructure.inverseDualCompRho A) (boundaryOps.twist A))) := by
  rw [← L.twice A]
  exact geometricBarComponent_embedding symmetricLaws boundaryGeometry A

attribute [local irreducible] CBU.instCategory CBU.tensor barObject tensorMap CBU.dagger barMap

local infixr:70 " ⊠ " => CBU.tensor L.diagrams.laws.ketBoundaryIsos.partialComposition (cylinders.collars ht) L.diagrams.laws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap L.diagrams.laws.ketBoundaryIsos.partialComposition (cylinders.collars ht) L.diagrams.laws.tensorGlue

theorem geometric_double_tensor (X Y : CBU.{w} bordisms.tracePairingData partitionFunction 𝔉) :
    tensorDoublePath symmetricLaws boundaryGeometry.unitorLaws partitionFunction 𝔉 μᵍ hμᵍ X Y =
      geometricBarComponent symmetricLaws boundaryGeometry.unitorLaws (X ⊠ Y) :=
  tensorDoublePath_of_ketLaws symmetricLaws boundaryGeometry L.conjugation L.ketLaws X Y

theorem symmetric_double_tensor (sectors : SectorRepresentatives bordisms.tracePairingData partitionFunction 𝔉)
    (X Y : CBU.{w} bordisms.tracePairingData partitionFunction 𝔉) :
    (symmetricBarComponent symmetricLaws boundaryGeometry sectors X ⊠ₘ symmetricBarComponent symmetricLaws boundaryGeometry sectors Y) ≫
        (barTensorIso symmetricLaws boundaryGeometry.unitorLaws μᵍ hμᵍ
          (barObject symmetricLaws boundaryGeometry.unitorLaws X) (barObject symmetricLaws boundaryGeometry.unitorLaws Y)).hom ≫
        barMap symmetricLaws boundaryGeometry.unitorLaws (barTensorIso symmetricLaws boundaryGeometry.unitorLaws μᵍ hμᵍ X Y).hom =
      symmetricBarComponent symmetricLaws boundaryGeometry sectors (X ⊠ Y) :=
  symmetricBarComponent_tensor symmetricLaws boundaryGeometry L.conjugation L.ketLaws sectors X Y

end Wormholes.Bordisms.BordismIdentities
