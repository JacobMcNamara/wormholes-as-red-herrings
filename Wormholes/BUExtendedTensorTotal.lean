module

public import Wormholes.BUExtendedIncoming
public import Wormholes.BUExtendedBoundaryPair
public import Wormholes.BUTensorSummandMaps

/-!
# Totality under the tensor of two support projections

Products of incoming arrows include every label of the ambient tensor
sum up to the unitary identifying a pair of singletons with a singleton.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 135000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws)

variable (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)

local notation "𝒵map" => extendedMap sectors cylinders
local notation "𝒵obj" => extendedSpace sectors cylinders

variable (tensorators : symmetricLaws.TensoratorMatrices sectors) {A B C V : Obj}

local notation "d[" X "]" => (⟨X⟩ : CBUvN bordisms partitionFunction traceFolds)
local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.coherent.gluing
local infixr:70 " ⊠ᵈ " => symmetricLaws.ketBoundaryIsos.partialComposition.vNTensorMap partitionFunction traceFolds cylinders symmetricLaws.coherent.gluing

attribute [local irreducible] embedding extendedMap boundaryPair tensorMap

variable {X Y X' Y' : CBU.{w} bordisms partitionFunction traceFolds}

theorem extendedMap_strip_iso (i : X ≅ Y) (hi : i.inv = dagger i.hom)
    (f : Y ⟶ X') (z : 𝒵obj X') (h : 𝒵map (dagger (i.hom ≫ f)) z = 0) :
    𝒵map (dagger f) z = 0 := by
  rw [dagger_comp, extendedMap_comp, ContinuousLinearMap.comp_apply, ← hi] at h
  apply (extendedUnitary sectors cylinders i hi).symm.injective
  rw [map_zero]
  exact h

theorem extendedManifold_tensor_total (X Y : CBU.{w} bordisms partitionFunction traceFolds) (z : 𝒵obj (X ⊠ Y))
    (hz : ∀ (i : X.ambient.Index) (j : Y.ambient.Index),
      𝒵map (dagger (X.summandToImage i ⊠ₘ Y.summandToImage j)) z = 0) :
    z = 0 := by
  apply extendedManifold_total sectors cylinders
  rintro ⟨i,j⟩
  exact extendedMap_strip_iso sectors (embeddingTensor symmetricLaws (X.ambient.summandObject i)
    (Y.ambient.summandObject j))
    (embeddingTensor_unitary symmetricLaws (X.ambient.summandObject i) (Y.ambient.summandObject j))
    ((X ⊠ Y).summandToImage (i,j)) z (by
      have h := hz i j
      rw [tensorMap_summandToImage] at h
      exact h)

theorem extendedMap_pure_total {L M : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    (f : X ⟶ Y) (p : HilbertPair L M (𝒵obj X)) (z : 𝒵obj Y)
    (hz : ∀ x y, inner ℂ (𝒵map f (p.pure x y)) z = 0) :
    𝒵map (dagger f) z = 0 := by
  rw [extendedMap_dagger]
  apply (Submodule.dense_iff_topologicalClosure_eq_top.mpr p.pure_dense).eq_zero_of_inner_right ℂ
  intro v hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨x, y, rfl⟩ := hv
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact hz x y
  | zero => exact inner_zero_left _
  | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
  | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]

end Wormholes.TracePairingData.CBU
