module

public import Wormholes.BUTensorCornerIso
public import Wormholes.BUTensorCornerUnit
public import Wormholes.BUTensorPentagon

/-!
# Coherence on all projection images

Restriction respects composition and tensoring. Thus the ambient paths
of the pentagon, triangle and symmetry restrict to the asserted paths.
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

variable (C : boundaryOps.FaithfulCarrier)
include C

theorem tensorSymmetry (X Y : CBU.{w} bordisms partitionFunction traceFolds) :
    (tensorSwap symmetricLaws X Y).hom ≫ (tensorSwap symmetricLaws Y X).hom = 𝟙 (X ⊠ Y) :=
  ((ambient_tensorSwap symmetricLaws X Y).comp (ambient_tensorSwap symmetricLaws Y X)).eq
    (AmbientMap.id (X ⊠ Y)) (BUSum.tensorSymmetry symmetricLaws C X.ambient Y.ambient)

theorem tensorPentagon (W X Y V : CBU.{w} bordisms partitionFunction traceFolds) :
    ((tensorAssoc symmetricLaws W X Y).hom ⊠ₘ 𝟙 V) ≫ (tensorAssoc symmetricLaws W (X ⊠ Y) V).hom ≫
      (𝟙 W ⊠ₘ (tensorAssoc symmetricLaws X Y V).hom) =
    (tensorAssoc symmetricLaws (W ⊠ X) Y V).hom ≫ (tensorAssoc symmetricLaws W X (Y ⊠ V)).hom := by
  have l := (ambient_tensorAssoc symmetricLaws W X Y).tensor (AmbientMap.id V)
    symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
  have r := (AmbientMap.id W).tensor (ambient_tensorAssoc symmetricLaws X Y V)
    symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
  exact (l.comp ((ambient_tensorAssoc symmetricLaws W (X ⊠ Y) V).comp r)).eq
    ((ambient_tensorAssoc symmetricLaws (W ⊠ X) Y V).comp (ambient_tensorAssoc symmetricLaws W X (Y ⊠ V)))
    (BUSum.tensorPentagon symmetricLaws C W.ambient X.ambient Y.ambient V.ambient)

theorem tensorTriangle (unitorLaws : boundaryOps.UnitorLaws) (X Y : CBU.{w} bordisms partitionFunction
    traceFolds) :
    ((insertR symmetricLaws unitorLaws X).hom ⊠ₘ 𝟙 Y) ≫ (tensorAssoc symmetricLaws X (tensorUnit spatial
      partitionFunction traceFolds) Y).hom =
      (𝟙 X ⊠ₘ (insertL symmetricLaws unitorLaws Y).hom) := by
  have l := (ambient_insertR symmetricLaws unitorLaws X).tensor (AmbientMap.id Y)
    symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
  have r := (AmbientMap.id X).tensor (ambient_insertL symmetricLaws unitorLaws Y)
    symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
  exact (l.comp (ambient_tensorAssoc symmetricLaws X (tensorUnit spatial partitionFunction traceFolds) Y)).eq r
    (BUSum.tensorTriangle symmetricLaws C X.ambient Y.ambient)

theorem tensorTriangle_inv (unitorLaws : boundaryOps.UnitorLaws) (X Y : CBU.{w} bordisms partitionFunction
    traceFolds) :
    (tensorAssoc symmetricLaws X (tensorUnit spatial partitionFunction traceFolds) Y).hom ≫
      (𝟙 X ⊠ₘ (insertL symmetricLaws unitorLaws Y).inv) =
      ((insertR symmetricLaws unitorLaws X).inv ⊠ₘ 𝟙 Y) := by
  have h := congrArg (fun f => ((insertR symmetricLaws unitorLaws X).inv ⊠ₘ 𝟙 Y) ≫ f ≫
    (𝟙 X ⊠ₘ (insertL symmetricLaws unitorLaws Y).inv)) (tensorTriangle symmetricLaws C unitorLaws X Y)
  rw [← Category.assoc, ← Category.assoc, ← tensorMap_comp, Iso.inv_hom_id,
    Category.id_comp, tensorMap_id, Category.id_comp, ← tensorMap_comp,
    Iso.hom_inv_id, Category.id_comp, tensorMap_id, Category.comp_id] at h
  exact h

end Wormholes.TracePairingData.CBU
