module

public import Wormholes.BUPivotalHermitianStructure
public import Wormholes.BUBarDoubleMonoidal

/-!
# Symmetric monoidal conjugation on the baby universe category

Use the identity for |N ⊔ M⟩_Bord to identify the tensor product
isomorphism for conjugation. Both pivotal structures j_† and j_sym
are monoidal with respect to this tensor product isomorphism. Their
relation to the twist is computed in BUPivotalHermitianStructure.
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

local notation "𝕄" => CBU.monoidal symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws

variable (partitionFunction : PartitionFunction bordisms.reflection)

@[instance_reducible] def barBraided :
    letI : MonoidalCategory (CBU.{w} bordisms.tracePairingData partitionFunction 𝔉) := 𝕄
    letI := CBU.symmetric.{w} symmetricLaws boundaryGeometry.carrier boundaryGeometry.unitorLaws (partitionFunction :=
      partitionFunction) (traceFolds := 𝔉)
    (barFunctor.{w} symmetricLaws boundaryGeometry.unitorLaws (partitionFunction := partitionFunction) (traceFolds := 𝔉)).Braided :=
  geometricBarBraided symmetricLaws boundaryGeometry L.conjugation L.ketLaws partitionFunction 𝔉

theorem geometric_double_monoidal :
    letI : MonoidalCategory (CBU.{w} bordisms.tracePairingData partitionFunction 𝔉) := 𝕄
    letI := geometricBarMonoidal.{w} symmetricLaws boundaryGeometry L.conjugation L.ketLaws partitionFunction 𝔉
    (geometricBarSquare.{w} symmetricLaws boundaryGeometry.unitorLaws (partitionFunction := partitionFunction)
      (traceFolds := 𝔉)).hom.IsMonoidal :=
  geometricBarSquare_monoidal symmetricLaws boundaryGeometry L.conjugation L.ketLaws partitionFunction 𝔉

variable {partitionFunction}

theorem symmetric_double_monoidal (sectors : SectorRepresentatives bordisms.tracePairingData partitionFunction
    𝔉) :
    letI : MonoidalCategory (CBU.{w} bordisms.tracePairingData partitionFunction 𝔉) := 𝕄
    letI := geometricBarMonoidal.{w} symmetricLaws boundaryGeometry L.conjugation L.ketLaws partitionFunction 𝔉
    (symmetricBarSquare.{w} symmetricLaws boundaryGeometry sectors).hom.IsMonoidal :=
  symmetricBarSquare_monoidal symmetricLaws boundaryGeometry L.conjugation L.ketLaws sectors

end Wormholes.Bordisms.BordismIdentities
