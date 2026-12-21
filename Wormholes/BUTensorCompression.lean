module

public import Wormholes.BUDimensionDistribution

/-!
# Compressing a positive tensor product

The tensor of two positive arrows is a dagger square. Resolving just
one leg gives a normal decomposition, and each compression acts on
the corresponding factor.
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

open scoped EndOrder

theorem tensorMap_nonneg {f : X ⟶ X} {g : Y ⟶ Y}
    (hf : 0 ≤ End.of f) (hg : 0 ≤ End.of g) : 0 ≤ End.of (f ⊠ₘ g) := by
  obtain ⟨a,rfl⟩ := exists_square_of_nonneg hf
  obtain ⟨b,rfl⟩ := exists_square_of_nonneg hg
  rw [tensorMap_comp, tensorMap_dagger]
  exact star_mul_self_nonneg (End.of (a ⊠ₘ b))

theorem tensorMap_compress_left (a : X' ⟶ X) (f : X ⟶ X) (g : Y ⟶ Y) :
    (a ⊠ₘ 𝟙 Y) ≫ (f ⊠ₘ g) ≫ dagger (a ⊠ₘ 𝟙 Y) =
      (a ≫ f ≫ dagger a) ⊠ₘ g := by
  rw [← tensorMap_dagger, dagger_id, ← tensorMap_comp, ← tensorMap_comp, Category.id_comp,
    Category.comp_id]

theorem tensorMap_compress_right (a : Y' ⟶ Y) (f : X ⟶ X) (g : Y ⟶ Y) :
    (𝟙 X ⊠ₘ a) ≫ (f ⊠ₘ g) ≫ dagger (𝟙 X ⊠ₘ a) =
      f ⊠ₘ (a ≫ g ≫ dagger a) := by
  rw [← tensorMap_dagger, dagger_id, ← tensorMap_comp, ← tensorMap_comp, Category.id_comp,
    Category.comp_id]

namespace SectorResolution

theorem normal_left (d : SectorResolution X) (Y : CBU.{w} bordisms partitionFunction traceFolds) :
    HasSum (fun i : d.occurrences => weak (dagger (i.val.inclusion ⊠ₘ 𝟙 Y) ≫ (i.val.inclusion ⊠ₘ 𝟙 Y)))
      (weak (𝟙 (X ⊠ Y))) := by
  have h := hasSum_tensorMap_left symmetricLaws.ketBoundaryIsos.partialComposition cylinders
    symmetricLaws.tensorGlue (𝟙 Y) d.normal
  rw [tensorMap_id] at h
  refine h.congr_fun ?_
  intro i
  rw [← tensorMap_dagger, dagger_id, ← tensorMap_comp, Category.id_comp, SectorIn.range]

theorem normal_right (X : CBU.{w} bordisms partitionFunction traceFolds) (d : SectorResolution Y) :
    HasSum (fun i : d.occurrences => weak (dagger (𝟙 X ⊠ₘ i.val.inclusion) ≫ (𝟙 X ⊠ₘ i.val.inclusion)))
      (weak (𝟙 (X ⊠ Y))) := by
  have h := hasSum_tensorMap_right symmetricLaws.ketBoundaryIsos.partialComposition cylinders
    symmetricLaws.tensorGlue (𝟙 X) d.normal
  rw [tensorMap_id] at h
  refine h.congr_fun ?_
  intro i
  rw [← tensorMap_dagger, dagger_id, ← tensorMap_comp, Category.id_comp, SectorIn.range]

end SectorResolution
end Wormholes.TracePairingData.CBU
