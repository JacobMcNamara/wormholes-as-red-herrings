module

public import Wormholes.BUFiniteSnake
public import Wormholes.BUDaggerSnakes
public import Wormholes.TensorPresentationPair
public import Wormholes.BUMonoidal

/-!
# Necessity of finite multiplicity for duality

Either exact pairing forces every orthogonal sector resolution to be
finite. For the left dual we use the adjoint equation, so neither
direction depends on a choice of braiding.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (C : boundaryOps.FaithfulCarrier) (unitorLaws :
    boundaryOps.UnitorLaws) (twistLaws : boundaryOps.TwistLaws)
  {A B V A' B' V' : ProjectorImage bordisms partitionFunction traceFolds}
  {X Y W X' Y' W' : CBU.{w} bordisms partitionFunction traceFolds}

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

theorem finite_of_exact_right
    (p : letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws C unitorLaws
         ExactPairing X Y) (d : SectorResolution X) : Finite d.occurrences := by
  have hs := (tensorPresentation symmetricLaws C unitorLaws).snakeDual (X := Y) (Y := X) p
  dsimp only [tensorPresentation] at hs
  exact finite_of_snake symmetricLaws unitorLaws _ _ hs d

theorem finite_of_exact_left
    (p : letI : MonoidalCategory (CBU.{w} bordisms partitionFunction traceFolds) :=
      monoidal symmetricLaws C unitorLaws
         ExactPairing Y X) (d : SectorResolution X) : Finite d.occurrences := by
  have hs := (tensorPresentation symmetricLaws C unitorLaws).snakeSource (X := X) (Y := Y) p
  dsimp only [tensorPresentation] at hs
  exact finite_of_snake symmetricLaws unitorLaws _ _ (dagger_snake_source symmetricLaws unitorLaws _ _ hs) d

end Wormholes.TracePairingData.CBU
