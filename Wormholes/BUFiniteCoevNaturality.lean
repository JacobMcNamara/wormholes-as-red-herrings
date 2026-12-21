module

public import Wormholes.BUFiniteCylinder
public import Wormholes.BUImageTensor
public import Wormholes.BURepresentedDimension
public import Wormholes.BoundaryGeometry

/-!
# Coevaluation under a unitary isomorphism

The transpose of a unitary is the conjugate of its inverse.
Apply this identity to the comparison for a disjoint union of
projector images to compute the coevaluation of their product.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws)

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

theorem finiteCoev_transport (unitorLaws : boundaryOps.UnitorLaws) {X Y : CBU.{w} bordisms partitionFunction
    traceFolds}
    (hx : IsFiniteDimensional cylinders X) (hy : IsFiniteDimensional cylinders Y)
    (e : X ≅ Y) (he : e.inv = dagger e.hom) :
    finiteCoev symmetricLaws unitorLaws hx = finiteCoev symmetricLaws unitorLaws hy ≫
      (e.inv ⊠ₘ barMap symmetricLaws unitorLaws e.inv) := by
  calc
    _ = (finiteCoev symmetricLaws unitorLaws hx ≫ (e.hom ⊠ₘ 𝟙 _)) ≫ (e.inv ⊠ₘ 𝟙 _) := by
      rw [Category.assoc, ← tensorMap_comp, e.hom_inv_id, Category.id_comp,
        tensorMap_id, Category.comp_id]
    _ = _ := by
      rw [finiteCoev_slide symmetricLaws unitorLaws hx hy, ← he, Category.assoc, ← tensorMap_comp,
        Category.id_comp, Category.comp_id]

theorem finiteCoev_imageTensor (boundaryGeometry : boundaryOps.BoundaryGeometry)
    {A B : ProjectorImage bordisms partitionFunction traceFolds}
    (a : A.HSProjector) (b : B.HSProjector)
    (h : IsFiniteDimensional cylinders (ofProjector.{w} A ⊠ ofProjector.{w} B)) :
    finiteCoev symmetricLaws boundaryGeometry.unitorLaws h = barCoev symmetricLaws boundaryGeometry.unitorLaws
      (symmetricLaws.prodHSProjector a b) ≫
      ((imageTensor symmetricLaws A B).inv ⊠ₘ barMap symmetricLaws boundaryGeometry.unitorLaws
        (imageTensor symmetricLaws A B).inv) := by
  have hp : IsFiniteDimensional cylinders (ofProjector.{w} (symmetricLaws.prod A B)) := by
    rw [IsFiniteDimensional, dimension_of_hsProjector cylinders (symmetricLaws.prodHSProjector a b)]
    exact ENNReal.ofReal_ne_top
  rw [finiteCoev_transport symmetricLaws boundaryGeometry.unitorLaws h hp (imageTensor symmetricLaws A B)
    (imageTensor_unitary symmetricLaws A B), finiteCoev_geometric symmetricLaws boundaryGeometry.unitorLaws
      (symmetricLaws.prodHSProjector a b)]

end Wormholes.TracePairingData.CBU
