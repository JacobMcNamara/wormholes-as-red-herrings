module

public import Wormholes.BUCompletedDoubleComparison
public import Wormholes.BUBarSquareTensorTest

/-!
# The two double identifications respect the same product comparison

Multiplicativity of parity carries the tensor equation for the dagger
comparison into the tensor equation for the symmetric comparison.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 24000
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


local notation "conjugateObj" => barObject symmetricLaws boundaryGeometry.unitorLaws
local notation "conjugateMap" => barMap symmetricLaws boundaryGeometry.unitorLaws


variable (μ : ∀ A B, boundaryOps.Iso (disjointUnion.obj (kets.bar A) (kets.bar B))
  (kets.bar (disjointUnion.obj A B)))
  (hμ : ∀ {A B C V} (f : bordisms.Hom A B) (g : bordisms.Hom C V),
    boundaryOps.post (μ B V) (boundaryOps.pre (μ A C) (disjointUnion.pair (symmetricLaws.glue.conj f)
      (symmetricLaws.glue.conj g))) =
      symmetricLaws.glue.conj (disjointUnion.pair f g))
  (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)

local notation "Φ" => barTensorIso symmetricLaws boundaryGeometry.unitorLaws μ hμ
local notation "jˢ" => symmetricBarComponent symmetricLaws boundaryGeometry sectors
local notation "daggerComparison" => geometricBarComponent symmetricLaws boundaryGeometry.unitorLaws

attribute [local irreducible] completedTwist geometricBarComponent barTensorIso

theorem symmetricBarComponent_tensor_of_path
    (hd : tensorDoublePath symmetricLaws boundaryGeometry.unitorLaws partitionFunction traceFolds μ hμ X Y =
      daggerComparison (X ⊠ Y)) :
    (jˢ X ⊠ₘ jˢ Y) ≫ (Φ (conjugateObj X) (conjugateObj Y)).hom ≫ conjugateMap (Φ X Y).hom = jˢ (X ⊠ Y) := by
  rw [symmetricBarComponent, symmetricBarComponent, symmetricBarComponent, tensorMap_comp,
    Category.assoc, completedTwist_tensor]
  exact congrArg (fun f => (completedTwist symmetricLaws boundaryGeometry sectors X ⊠ₘ completedTwist
    symmetricLaws boundaryGeometry sectors Y) ≫ f) hd

end Wormholes.TracePairingData.CBU
