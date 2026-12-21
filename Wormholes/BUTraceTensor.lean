module

public import Wormholes.BUDimensionTensor
public import Wormholes.BUTensorCompression
public import Wormholes.BUTraceScalar
public import Wormholes.BUTraceCompression

/-!
# Multiplicativity of the positive trace on the completion

A compression to a single occurrence is scalar. Resolve each leg
separately, leaving the other leg fixed. This calculation works for
infinite traces and includes the tensor product with a zero object.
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

theorem IsSector.compression_scalar (h : IsSector X') (a : X' ⟶ X) {f : X ⟶ X}
    (hf : 0 ≤ End.of f) :
    ∃ c : ℝ, 0 ≤ c ∧ a ≫ f ≫ dagger a = (c : ℂ) • 𝟙 X' := by
  obtain ⟨b,rfl⟩ := exists_square_of_nonneg hf
  refine ⟨‖a ≫ b‖ ^ 2, sq_nonneg _, ?_⟩
  have he := sectorGram_spec h (a ≫ b) (a ≫ b)
  rw [sectorGram_self, dagger_comp] at he
  simpa only [Category.assoc] using he

theorem positiveTrace_tensor_id_left (X : CBU.{w} bordisms partitionFunction traceFolds)
    {g : Y ⟶ Y} (hg : 0 ≤ End.of g) :
    positiveTrace cylinders (𝟙 X ⊠ₘ g) = dimension cylinders X * positiveTrace cylinders g := by
  obtain ⟨d⟩ := atomic cylinders Y
  have hX : 0 ≤ End.of (𝟙 X) := (show 0 ≤ (1 : End X) from zero_le_one)
  refine (trace_of_decomposition cylinders
    (Y := fun i : d.occurrences => X ⊠ ofProjector.{w} i.val.obj)
    (fun i => 𝟙 X ⊠ₘ i.val.inclusion) (d.normal_right symmetricLaws X) (tensorMap_nonneg symmetricLaws hX hg)).trans ?_
  rw [d.trace_compression cylinders hg, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro i
  obtain ⟨c,hc,he⟩ := (d.sector cylinders i).compression_scalar i.val.inclusion hg
  rw [tensorMap_compress_right, he, tensorMap_smul_right, tensorMap_id,
    positiveTrace_smul_id cylinders c hc, positiveTrace_smul_id cylinders c hc, dimension_tensor, mul_left_comm]

theorem positiveTrace_tensor {f : X ⟶ X} {g : Y ⟶ Y}
    (hf : 0 ≤ End.of f) (hg : 0 ≤ End.of g) :
    positiveTrace cylinders (f ⊠ₘ g) = positiveTrace cylinders f * positiveTrace cylinders g := by
  obtain ⟨d⟩ := atomic cylinders X
  refine (trace_of_decomposition cylinders
    (Y := fun i : d.occurrences => ofProjector.{w} i.val.obj ⊠ Y)
    (fun i => i.val.inclusion ⊠ₘ 𝟙 Y) (d.normal_left symmetricLaws Y)
      (tensorMap_nonneg symmetricLaws hf hg)).trans ?_
  rw [d.trace_compression cylinders hf, ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro i
  obtain ⟨c,hc,he⟩ := (d.sector cylinders i).compression_scalar i.val.inclusion hf
  have hi : 0 ≤ End.of (𝟙 (ofProjector.{w} i.val.obj)) :=
    (show 0 ≤ (1 : End (ofProjector.{w} i.val.obj)) from zero_le_one)
  rw [tensorMap_compress_left, he, tensorMap_smul_left, positiveTrace_smul_id cylinders c hc,
    positiveTrace_smul cylinders c hc (tensorMap_nonneg symmetricLaws hi hg), positiveTrace_tensor_id_left
      symmetricLaws _ hg,
    mul_assoc]

end Wormholes.TracePairingData.CBU
