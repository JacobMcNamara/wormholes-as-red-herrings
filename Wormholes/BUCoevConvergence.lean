module

public import Wormholes.BUCompressedCylinder
public import Wormholes.BUBarFunctor
public import Wormholes.BUTensorCornerUnit
public import Wormholes.BUTensorWeakSum

/-!
# Norm convergence of compressed cylinders

For a Hilbert–Schmidt projection, convergence of the compressed
cylinders in Hilbert–Schmidt norm implies convergence in operator
norm. Tensoring with an identity on either side and applying to a
fixed coevaluation preserves this convergence.
-/

@[expose] public noncomputable section

open CategoryTheory Filter
open scoped Topology

namespace Wormholes.TracePairingData.CBU

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 60000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}

theorem cylinderEnd_tendsto (cylinders : bordisms.CylinderSemigroup)
    {A : ProjectorImage bordisms partitionFunction traceFolds} (a : A.HSProjector) :
    Tendsto (fun s => imageMap.{w} (cylinderEnd cylinders A s)) (𝓝[>] 0)
      (𝓝 (𝟙 (ofProjector A))) := by
  have h : Tendsto (cylinderEnd cylinders A) (𝓝[>] 0) (𝓝 (𝟙 A)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) ?_
      (tendsto_iff_norm_sub_tendsto_zero.mp (cylinderKet_tendsto cylinders a))
    intro s
    have he : cornerToVn partitionFunction traceFolds A A (cylinderEnd cylinders A s - 𝟙 A) =
        vNOfHS partitionFunction traceFolds (cylinderKet cylinders A s - a.ket) := by
      apply Subtype.ext
      change (cylinderEnd cylinders A s).val - A.projector = regularL partitionFunction traceFolds _
      rw [← cylinderKet_regular, ← a.eq]
      funext V
      exact (map_sub (compose partitionFunction traceFolds V A.obj A.obj) _ _).symm
    change ‖cornerToVn partitionFunction traceFolds A A (cylinderEnd cylinders A s - 𝟙 A)‖ ≤ _
    rw [he]
    exact vNOfHS_norm_le partitionFunction traceFolds _
  exact (imageHomEquiv.{w} A A).continuous.continuousAt.tendsto.comp h

variable {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders :
  bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) {X Y : CBU.{w} bordisms partitionFunction traceFolds}

local infixr:70 " ⊠ " => tensor symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue
local infixr:70 " ⊠ₘ " => tensorMap symmetricLaws.ketBoundaryIsos.partialComposition cylinders symmetricLaws.tensorGlue

theorem coev_tensor_tendsto (c : tensorUnit spatial partitionFunction traceFolds ⟶ X ⊠ Y) {f : ℝ → (X ⟶ X)}
    (hf : Tendsto f (𝓝[>] 0) (𝓝 (𝟙 X))) :
    Tendsto (fun s => c ≫ (f s ⊠ₘ 𝟙 Y)) (𝓝[>] 0) (𝓝 c) := by
  let T : (X ⟶ X) →L[ℂ] (X ⊠ Y ⟶ X ⊠ Y) :=
    (tensorMapLinearLeft (X := X) (X' := X) symmetricLaws.ketBoundaryIsos.partialComposition cylinders
      symmetricLaws.tensorGlue (𝟙 Y)).mkContinuous ‖𝟙 Y‖
      (fun g => (tensorMap_norm_le symmetricLaws.ketBoundaryIsos.partialComposition cylinders
        symmetricLaws.tensorGlue g (𝟙 Y)).trans_eq (mul_comm _ _))
  have hT := (T.continuous.tendsto (𝟙 X)).comp hf
  change Tendsto (fun s => f s ⊠ₘ 𝟙 Y) _ (𝓝 (𝟙 X ⊠ₘ 𝟙 Y)) at hT
  rw [tensorMap_id] at hT
  have ht := ((precompCLM (V := X ⊠ Y) c).continuous.tendsto (𝟙 (X ⊠ Y))).comp hT
  change Tendsto (fun s => c ≫ (f s ⊠ₘ 𝟙 Y)) _ (𝓝 (c ≫ 𝟙 (X ⊠ Y))) at ht
  rwa [Category.comp_id] at ht

theorem evAdjoint_tensor_tendsto (c : tensorUnit spatial partitionFunction traceFolds ⟶ Y ⊠ X) {f : ℝ → (X ⟶ X)}
    (hf : Tendsto f (𝓝[>] 0) (𝓝 (𝟙 X))) :
    Tendsto (fun s => c ≫ (𝟙 Y ⊠ₘ f s)) (𝓝[>] 0) (𝓝 c) := by
  let T : (X ⟶ X) →L[ℂ] (Y ⊠ X ⟶ Y ⊠ X) :=
    (tensorMapLinearRight (Y := X) (Y' := X) symmetricLaws.ketBoundaryIsos.partialComposition cylinders
      symmetricLaws.tensorGlue (𝟙 Y)).mkContinuous ‖𝟙 Y‖
      (fun g => tensorMap_norm_le symmetricLaws.ketBoundaryIsos.partialComposition cylinders
        symmetricLaws.tensorGlue (𝟙 Y) g)
  have hT := (T.continuous.tendsto (𝟙 X)).comp hf
  change Tendsto (fun s => 𝟙 Y ⊠ₘ f s) _ (𝓝 (𝟙 Y ⊠ₘ 𝟙 X)) at hT
  rw [tensorMap_id] at hT
  have ht := ((precompCLM (V := Y ⊠ X) c).continuous.tendsto (𝟙 (Y ⊠ X))).comp hT
  change Tendsto (fun s => c ≫ (𝟙 Y ⊠ₘ f s)) _ (𝓝 (c ≫ 𝟙 (Y ⊠ X))) at ht
  rwa [Category.comp_id] at ht

end Wormholes.TracePairingData.CBU
