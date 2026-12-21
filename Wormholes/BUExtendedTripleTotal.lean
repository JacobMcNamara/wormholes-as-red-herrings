module

public import Wormholes.BUExtendedTensorTotal

/-!
# Density of tensors from triples of spatial manifolds

The tensor product of the last two summands agrees with the
corresponding summand of the tensor product up to a unitary
isomorphism. Cancelling it reduces the density assertion to the
case of two factors.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 50000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (sectors : SectorRepresentatives bordisms partitionFunction
    traceFolds)

local notation "𝒵map" => extendedMap sectors cylinders
local notation "𝒵obj" => extendedSpace sectors cylinders
local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing

attribute [local irreducible] embedding extendedMap tensorMap

private theorem cancel_right_comparison {A B C X Y : CBU.{w} bordisms partitionFunction traceFolds}
    (f : A ⟶ X) (g : B ⟶ Y) (v : C ⟶ Y) (e : C ≅ B)
    (he : e.inv = dagger e.hom) (hv : v = e.hom ≫ g) (z : 𝒵obj (X ⊠ Y))
    (h : 𝒵map (dagger f ⊠ₘ dagger v) z = 0) :
    𝒵map (dagger (f ⊠ₘ g)) z = 0 := by
  have hc : (dagger f ⊠ₘ dagger v) ≫ (𝟙 A ⊠ₘ e.hom) = dagger (f ⊠ₘ g) := by
    rw [← tensorMap_comp, Category.comp_id, hv, dagger_comp, ← he, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, tensorMap_dagger]
  rw [← hc, extendedMap_comp, ContinuousLinearMap.comp_apply, h, map_zero]

theorem extendedManifold_triple_total (X Y V : CBU.{w} bordisms partitionFunction traceFolds)
    (z : 𝒵obj (X ⊠ Y ⊠ V))
    (h : ∀ (i : X.ambient.Index) (j : Y.ambient.Index) (k : V.ambient.Index),
      𝒵map (dagger (X.summandToImage i) ⊠ₘ dagger (Y.summandToImage j) ⊠ₘ dagger (V.summandToImage k)) z = 0) :
    z = 0 := by
  apply extendedManifold_tensor_total symmetricLaws sectors X (Y ⊠ V) z
  rintro i ⟨j,k⟩
  have hz := h i j k
  rw [tensorMap_dagger] at hz
  exact cancel_right_comparison symmetricLaws sectors (X.summandToImage i) ((Y ⊠ V).summandToImage (j,k))
    (Y.summandToImage j ⊠ₘ V.summandToImage k) (embeddingTensor symmetricLaws (Y.ambient.summandObject j)
      (V.ambient.summandObject k))
    (embeddingTensor_unitary symmetricLaws _ _) (tensorMap_summandToImage symmetricLaws Y V j k) z hz

end Wormholes.TracePairingData.CBU
