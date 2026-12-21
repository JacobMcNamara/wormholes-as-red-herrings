module

public import Wormholes.BUCoevDoubleConjugation
public import Wormholes.BUFiniteDoubleReduction
public import Wormholes.BUBarDoubleImage
public import Wormholes.BUDoubleConjugateImage
public import Wormholes.BUImageCoevSymmetry

/-!
# Identifying ev_X† with coev_{X̄} under the map X → X̄̄

For the image of a projector, use the exchange identity on the ket
of its identity morphism. Decompose a finite-dimensional object X
into simple objects and use naturality to obtain
(1_{X̄} ⊔ j_†(X)) ∘ ev_X† = coev_{X̄}.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 60000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (boundaryGeometry : boundaryOps.BoundaryGeometry)
  {A B V A' B' V' : ProjectorImage bordisms partitionFunction traceFolds}
  {X Y W X' Y' W' : CBU.{w} bordisms partitionFunction traceFolds}

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

attribute [local irreducible] CBU.instCategory tensor barObject tensorMap dagger barMap


local notation "coev" => finiteCoev symmetricLaws boundaryGeometry.unitorLaws
local notation "evAdjoint" => finiteEvAdjoint symmetricLaws boundaryGeometry.unitorLaws boundaryGeometry.twistLaws
local notation "daggerComparison" => geometricBarComponent symmetricLaws boundaryGeometry.unitorLaws

theorem finiteCoev_double_image (a : A.HSProjector)
    (ha : IsFiniteDimensional cylinders (ofProjector.{w} A)) :
    evAdjoint ha ≫ (𝟙 _ ⊠ₘ daggerComparison (ofProjector A)) = coev (ha.bar symmetricLaws boundaryGeometry) := by
  let d := (symmetricLaws.doubleProjectionIso boundaryGeometry.unitorLaws a).hom
  have hd := symmetricLaws.realizesPost_doubleProjectionIso boundaryGeometry.unitorLaws a
  exact finiteCoev_double_of_image symmetricLaws boundaryGeometry a ha d
    (geometricBarComponent_image symmetricLaws boundaryGeometry.unitorLaws a d hd)
    (symmetricLaws.evAdjoint_double boundaryGeometry.unitorLaws boundaryGeometry.twistLaws a d hd)

theorem finiteCoev_double (hx : IsFiniteDimensional cylinders X) :
    evAdjoint hx ≫ (𝟙 _ ⊠ₘ daggerComparison X) = coev (hx.bar symmetricLaws boundaryGeometry) :=
  finiteCoev_double_of_sectors symmetricLaws boundaryGeometry hx (fun A a =>
    finiteCoev_double_image symmetricLaws boundaryGeometry (A.hsProjector cylinders a)
      ((sector_of_minimal cylinders A a).finiteDimensional cylinders))

end Wormholes.TracePairingData.CBU
