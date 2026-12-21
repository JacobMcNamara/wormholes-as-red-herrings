module

public import Wormholes.BUSingletonAssoc
public import Wormholes.BUImageSquare
public import Wormholes.BUImagePost
public import Wormholes.BUTensorCornerIso

/-!
# Associators and swaps on represented projection images

The two structural operators on supported arrows are restrictions of
the same ambient relabelings. The remaining comparison is the change
from iterated pairs of singleton indices to a single index.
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
  (symmetricLaws : boundaryOps.SymmetricLaws)
  {A B V A' B' V' : ProjectorImage bordisms partitionFunction traceFolds}
  {X Y W X' Y' W' : CBU.{w} bordisms partitionFunction traceFolds}

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

theorem projection_assoc (a : A.HSProjector) (b : B.HSProjector) (v : V.HSProjector) :
    ProjectionSquare
      (pairComparison symmetricLaws (imageTensor.{w} symmetricLaws A B).hom (𝟙 (ofProjector V)))
      (pairComparison symmetricLaws (𝟙 (ofProjector A)) (imageTensor symmetricLaws B V).hom)
      (tensorAssoc symmetricLaws (ofProjector A) (ofProjector B) (ofProjector V)).hom
      (symmetricLaws.assocIso a b v).hom := by
  have l := (ambient_imageTensor.{w} symmetricLaws A B).tensor (AmbientMap.id (ofProjector V))
    symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
  have r := (AmbientMap.id (ofProjector.{w} A)).tensor (ambient_imageTensor symmetricLaws B V)
    symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
  -- Match the parentheses in tensorSingleton_assoc before restricting.
  -- Reassociate only in CBU to keep the kernel from unfolding the ambient maps.
  have hl := l.comp ((ambient_imageTensor symmetricLaws (symmetricLaws.prod A B) V).comp
    (ambient_imageAssoc symmetricLaws a b v))
  have hr := r.comp (ambient_imageTensor symmetricLaws A (symmetricLaws.prod B V))
  exact (((ambient_tensorAssoc symmetricLaws (ofProjector A) (ofProjector B) (ofProjector V)).comp
    hr).eq hl (BUSum.tensorSingleton_assoc symmetricLaws (baseObject A) (baseObject B) (baseObject V))).trans
      (Category.assoc _ _ _).symm

theorem projection_swap (a : A.HSProjector) (b : B.HSProjector) :
    ProjectionSquare (imageTensor.{w} symmetricLaws A B).hom (imageTensor symmetricLaws B A).hom
      (tensorSwap symmetricLaws (ofProjector A) (ofProjector B)).hom (symmetricLaws.swapIso a b).hom :=
  ((ambient_tensorSwap symmetricLaws (ofProjector A) (ofProjector B)).comp
    (ambient_imageTensor symmetricLaws B A)).eq
    ((ambient_imageTensor symmetricLaws A B).comp (ambient_imageSwap symmetricLaws a b))
    (BUSum.tensorSingleton_swap symmetricLaws (baseObject A) (baseObject B))

end Wormholes.TracePairingData.CBU
