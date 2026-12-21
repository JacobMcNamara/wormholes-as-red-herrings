module

public import Wormholes.BUImageEmbedding
public import Wormholes.BUTensorEmbedding
public import Wormholes.BUAmbientMap
public import Wormholes.BUTensorGlue
public import Wormholes.TensoratorComponents

/-!
# Disjoint union on the embedded projection category

The singleton reindexing intertwines the two projection supports by
naturality on the underlying double commutant. Restricting this
unitary gives the comparison for all one-boundary projections,
including projections without a chosen representing ket.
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
  {X X' Y Y' V : ProjectorImage bordisms partitionFunction traceFolds}

@[simp] theorem imageMap_id (X : ProjectorImage bordisms partitionFunction traceFolds) :
    imageMap.{w} (𝟙 X) = 𝟙 (ofProjector.{w} X) := rfl

theorem imageMap_comp (f : X ⟶ Y) (g : Y ⟶ V) :
    imageMap.{w} (f ≫ g) = imageMap f ≫ imageMap g :=
  imageEmbedding.{w}.map_comp f g

@[simp] theorem imageMap_dagger (f : X ⟶ Y) :
    imageMap.{w} (imageDagger partitionFunction traceFolds f) = dagger (imageMap f) :=
  imageEmbedding_dagger f

variable {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders :
  bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws)

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

theorem imageTensor_support (X Y : ProjectorImage bordisms partitionFunction traceFolds) :
    (ofProjector.{w} X ⊠ ofProjector.{w} Y).projector ≫
        BUSum.tensorSingleton symmetricLaws (baseObject X) (baseObject Y) =
      BUSum.tensorSingleton symmetricLaws (baseObject X) (baseObject Y) ≫
        (ofProjector.{w} (symmetricLaws.prod X Y)).projector :=
  BUSum.tensorSingleton_natural symmetricLaws (baseMap (𝟙 X)) (baseMap (𝟙 Y))

/-- Identify the tensor of two embedded projections with the embedding
of the projection on the disjoint union. -/
def imageTensor (X Y : ProjectorImage bordisms partitionFunction traceFolds) :
    ofProjector.{w} X ⊠ ofProjector.{w} Y ≅ ofProjector.{w} (symmetricLaws.prod X Y) :=
  restrictUnitary (X := ofProjector.{w} X ⊠ ofProjector.{w} Y)
    (Y := ofProjector.{w} (symmetricLaws.prod X Y))
    (BUSum.tensorSingleton symmetricLaws (baseObject X) (baseObject Y))
    (BUSum.tensorSingleton_dagger symmetricLaws (baseObject X) (baseObject Y))
    (BUSum.dagger_tensorSingleton symmetricLaws (baseObject X) (baseObject Y))
    (imageTensor_support symmetricLaws X Y)

theorem imageTensor_unitary (X Y : ProjectorImage bordisms partitionFunction traceFolds) :
    (imageTensor.{w} symmetricLaws X Y).inv = dagger (imageTensor.{w} symmetricLaws X Y).hom := rfl

theorem ambient_imageTensor (X Y : ProjectorImage bordisms partitionFunction traceFolds) :
    AmbientMap (imageTensor.{w} symmetricLaws X Y).hom
      (BUSum.tensorSingleton symmetricLaws (baseObject X) (baseObject Y)) :=
  ⟨rfl, imageTensor_support symmetricLaws X Y⟩

theorem imageTensor_natural (f : X ⟶ X') (g : Y ⟶ Y') :
    (imageMap.{w} f ⊠ₘ imageMap.{w} g) ≫ (imageTensor symmetricLaws X' Y').hom =
      (imageTensor symmetricLaws X Y).hom ≫ imageMap (symmetricLaws.tensorMap f g) := by
  have hf : AmbientMap (imageMap.{w} f) (imageMap.{w} f).val :=
    ⟨(source_support _).symm, (target_support _).symm⟩
  have hg : AmbientMap (imageMap.{w} g) (imageMap.{w} g).val :=
    ⟨(source_support _).symm, (target_support _).symm⟩
  have hfg : AmbientMap (imageMap.{w} (symmetricLaws.tensorMap f g))
      (imageMap.{w} (symmetricLaws.tensorMap f g)).val :=
    ⟨(source_support _).symm, (target_support _).symm⟩
  exact ((hf.tensor hg symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue).comp
    (ambient_imageTensor symmetricLaws X' Y')).eq ((ambient_imageTensor symmetricLaws X Y).comp hfg)
    (BUSum.tensorSingleton_natural symmetricLaws (baseMap f) (baseMap g))

end Wormholes.TracePairingData.CBU
