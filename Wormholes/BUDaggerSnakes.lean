module

public import Wormholes.BUTensorCornerIso
public import Wormholes.BUTensorCornerUnit

/-!
# The adjoint conjugate equations on projection images

Taking the dagger of the two snake equations reverses the pairing.
The structural maps are unitary, so the new coevaluation is the
adjoint of the evaluation and the new evaluation is the adjoint of
the coevaluation. This construction uses no interchange of factors.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 60000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws)
  {X Y : CBU.{w} bordisms partitionFunction traceFolds}

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

theorem dagger_snake_source (b : tensorUnit spatial partitionFunction traceFolds ⟶ Y ⊠ X) (e : X ⊠ Y ⟶
    tensorUnit spatial partitionFunction traceFolds)
    (hs : (insertR symmetricLaws unitorLaws X).hom ≫ (𝟙 X ⊠ₘ b) ≫ (tensorAssoc symmetricLaws X Y X).inv ≫
      (e ⊠ₘ 𝟙 X) ≫ (insertL symmetricLaws unitorLaws X).inv = 𝟙 X) :
    (insertL symmetricLaws unitorLaws X).hom ≫ (dagger e ⊠ₘ 𝟙 X) ≫ (tensorAssoc symmetricLaws X Y X).hom ≫
      (𝟙 X ⊠ₘ dagger b) ≫ (insertR symmetricLaws unitorLaws X).inv = 𝟙 X := by
  simpa only [dagger_comp, ← tensorMap_dagger, dagger_id, insertL_unitary,
    insertR_unitary, tensorAssoc_unitary, dagger_dagger, Category.assoc] using congrArg dagger hs

theorem dagger_snake_dual (b : tensorUnit spatial partitionFunction traceFolds ⟶ Y ⊠ X) (e : X ⊠ Y ⟶
    tensorUnit spatial partitionFunction traceFolds)
    (hd : (insertL symmetricLaws unitorLaws Y).hom ≫ (b ⊠ₘ 𝟙 Y) ≫ (tensorAssoc symmetricLaws Y X Y).hom ≫
      (𝟙 Y ⊠ₘ e) ≫ (insertR symmetricLaws unitorLaws Y).inv = 𝟙 Y) :
    (insertR symmetricLaws unitorLaws Y).hom ≫ (𝟙 Y ⊠ₘ dagger e) ≫ (tensorAssoc symmetricLaws Y X Y).inv ≫
      (dagger b ⊠ₘ 𝟙 Y) ≫ (insertL symmetricLaws unitorLaws Y).inv = 𝟙 Y := by
  simpa only [dagger_comp, ← tensorMap_dagger, dagger_id, insertL_unitary,
    insertR_unitary, tensorAssoc_unitary, dagger_dagger, Category.assoc] using congrArg dagger hd

end Wormholes.TracePairingData.CBU
