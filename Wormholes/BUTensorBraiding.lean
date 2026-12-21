module

public import Wormholes.BUTensorCornerIso
public import Wormholes.BUTensorHexagon

/-!
# Braiding on the projection completion

Both hexagons restrict along the support projections. Inverse
reassociation is the dagger of the direct reassociation.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 60000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws)
  {X X' Y Y' V V' : CBU.{w} bordisms partitionFunction traceFolds}

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

theorem ambient_tensorAssoc_inv (X Y V : CBU.{w} bordisms partitionFunction traceFolds) :
    AmbientMap (tensorAssoc symmetricLaws X Y V).inv
      (BUSum.dagger (BUSum.tensorAssoc symmetricLaws X.ambient Y.ambient V.ambient)) :=
  (ambient_tensorAssoc symmetricLaws X Y V).dagger

variable (C : boundaryOps.FaithfulCarrier)
include C

theorem tensorHexagon_forward (X Y V : CBU.{w} bordisms partitionFunction traceFolds) :
    (tensorAssoc symmetricLaws X Y V).hom ≫ (tensorSwap symmetricLaws X (Y ⊠ V)).hom ≫
      (tensorAssoc symmetricLaws Y V X).hom =
    ((tensorSwap symmetricLaws X Y).hom ⊠ₘ 𝟙 V) ≫ (tensorAssoc symmetricLaws Y X V).hom ≫
      (𝟙 Y ⊠ₘ (tensorSwap symmetricLaws X V).hom) := by
  have l := (ambient_tensorSwap symmetricLaws X Y).tensor (AmbientMap.id V)
    symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
  have r := (AmbientMap.id Y).tensor (ambient_tensorSwap symmetricLaws X V)
    symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
  exact ((ambient_tensorAssoc symmetricLaws X Y V).comp
    ((ambient_tensorSwap symmetricLaws X (Y ⊠ V)).comp (ambient_tensorAssoc symmetricLaws Y V X))).eq
    (l.comp ((ambient_tensorAssoc symmetricLaws Y X V).comp r))
    (BUSum.tensorHexagon_forward symmetricLaws C X.ambient Y.ambient V.ambient)

theorem tensorHexagon_reverse (X Y V : CBU.{w} bordisms partitionFunction traceFolds) :
    (tensorAssoc symmetricLaws X Y V).inv ≫ (tensorSwap symmetricLaws (X ⊠ Y) V).hom ≫
      (tensorAssoc symmetricLaws V X Y).inv =
    (𝟙 X ⊠ₘ (tensorSwap symmetricLaws Y V).hom) ≫ (tensorAssoc symmetricLaws X V Y).inv ≫
      ((tensorSwap symmetricLaws X V).hom ⊠ₘ 𝟙 Y) := by
  have l := (AmbientMap.id X).tensor (ambient_tensorSwap symmetricLaws Y V)
    symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
  have r := (ambient_tensorSwap symmetricLaws X V).tensor (AmbientMap.id Y)
    symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
  exact ((ambient_tensorAssoc_inv symmetricLaws X Y V).comp
    ((ambient_tensorSwap symmetricLaws (X ⊠ Y) V).comp (ambient_tensorAssoc_inv symmetricLaws V X Y))).eq
    (l.comp ((ambient_tensorAssoc_inv symmetricLaws X V Y).comp r))
    (BUSum.tensorHexagon_reverse symmetricLaws C X.ambient Y.ambient V.ambient)

end Wormholes.TracePairingData.CBU
