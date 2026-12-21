module

public import Wormholes.BUProjectorImageDuality
public import Wormholes.BUTensorIsoCancel
public import Wormholes.BUImageBarMap
public import Wormholes.BUProjectedCoevTranspose

/-!
# Transpose identities for coev_X and ev_X†

The conjugation functor gives the conjugate of each morphism.
Taking the adjoint gives its transpose on the dual objects.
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

theorem barMap_transpose (a : A.HSProjector) (b : B.HSProjector) (f : A ⟶ B) :
    barMap symmetricLaws unitorLaws (dagger (imageMap.{w} f)) ≫ (imageBarIso symmetricLaws unitorLaws a).hom =
      (imageBarIso symmetricLaws unitorLaws b).hom ≫ imageMap (imageTranspose symmetricLaws unitorLaws a b
        f) := by
  rw [← imageMap_dagger]
  exact imageBarIso_natural symmetricLaws unitorLaws b a (imageDagger partitionFunction traceFolds f)
    (imageTranspose symmetricLaws unitorLaws a b f) (baseMap_imageTranspose symmetricLaws unitorLaws a b f)

theorem barCoev_slide (a : A.HSProjector) (b : B.HSProjector)
    (f : ofProjector.{w} A ⟶ ofProjector B) :
    barCoev symmetricLaws unitorLaws a ≫ (f ⊠ₘ 𝟙 _) =
      barCoev symmetricLaws unitorLaws b ≫ (𝟙 _ ⊠ₘ barMap symmetricLaws unitorLaws (dagger f)) := by
  obtain ⟨g, rfl⟩ := (imageEmbedding.{w} (bordisms := bordisms) (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)).map_surjective
    (X := A) (Y := B) f
  exact coev_slide_of_comparison symmetricLaws (imageBarIso symmetricLaws unitorLaws a)
    (imageBarIso symmetricLaws unitorLaws b)
    (barCoev symmetricLaws unitorLaws a) (barCoev symmetricLaws unitorLaws b) (projectedCoev symmetricLaws a)
      (projectedCoev symmetricLaws b)
    (imageMap g) (barMap symmetricLaws unitorLaws (dagger (imageMap g)))
    (imageMap (imageTranspose symmetricLaws unitorLaws a b g))
    (barCoev_map symmetricLaws unitorLaws a) (barCoev_map symmetricLaws unitorLaws b)
      (barMap_transpose symmetricLaws unitorLaws a b g)
    (projectedCoev_slide symmetricLaws unitorLaws a b g)

theorem barEvAdjoint_slide (a : A.HSProjector) (b : B.HSProjector)
    (f : ofProjector.{w} A ⟶ ofProjector B) :
    barEvAdjoint symmetricLaws unitorLaws twistLaws a ≫ (𝟙 _ ⊠ₘ f) =
      barEvAdjoint symmetricLaws unitorLaws twistLaws b ≫ (barMap symmetricLaws unitorLaws (dagger f) ⊠ₘ 𝟙
        _) := by
  obtain ⟨g, rfl⟩ := (imageEmbedding.{w} (bordisms := bordisms) (partitionFunction := partitionFunction)
    (traceFolds := traceFolds)).map_surjective
    (X := A) (Y := B) f
  exact evAdjoint_slide_of_comparison symmetricLaws (imageBarIso symmetricLaws unitorLaws a)
    (imageBarIso symmetricLaws unitorLaws b)
    (barEvAdjoint symmetricLaws unitorLaws twistLaws a) (barEvAdjoint symmetricLaws unitorLaws twistLaws b)
      (projectedEvAdjoint symmetricLaws twistLaws a)
    (projectedEvAdjoint symmetricLaws twistLaws b) (imageMap g) (barMap symmetricLaws unitorLaws (dagger
      (imageMap g)))
    (imageMap (imageTranspose symmetricLaws unitorLaws a b g))
    (barEvAdjoint_map symmetricLaws unitorLaws twistLaws a) (barEvAdjoint_map symmetricLaws unitorLaws
      twistLaws b) (barMap_transpose symmetricLaws unitorLaws a b g)
    (projectedEvAdjoint_slide symmetricLaws unitorLaws twistLaws a b g)

end Wormholes.TracePairingData.CBU
