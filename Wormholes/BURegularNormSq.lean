module

public import Wormholes.BURegularSupport

/-!
# The Hilbert–Schmidt norm in the regular representation

To compute tr(f†f), decompose the target into μ-sectors. On each
copy, the summand is a squared norm multiplied by d_μ. Taking
the sum identifies the trace with the Hilbert norm squared.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical ENNReal

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds} {A B V : Obj}
    (cylinders : bordisms.CylinderSemigroup)

local notation "I[" A "]" => identityProjector partitionFunction traceFolds A
local notation "E[" A "]" => ofProjector (identityProjector partitionFunction traceFolds A)

set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 80000

namespace SectorIn

variable {X Y : CBU.{w} bordisms partitionFunction traceFolds}

include cylinders in
theorem compressed_square (i : SectorIn Y) (f : X ⟶ Y) :
    dagger (f ≫ i.range) ≫ (f ≫ i.range) =
      ((‖i.inclusion ≫ dagger f‖ ^ 2 : ℝ) : ℂ) • i.range := by
  let k := i.inclusion ≫ dagger f
  have he : f ≫ i.range = dagger k ≫ i.inclusion := by
    dsimp only [k, range]
    rw [dagger_comp, dagger_dagger, Category.assoc]
  have h := sectorGram_spec (sector_of_minimal.{w} cylinders i.obj i.minimal) k k
  rw [sectorGram_self] at h
  rw [he, dagger_comp, dagger_dagger, Category.assoc, ← Category.assoc k, h,
    Linear.smul_comp, Category.id_comp, Linear.comp_smul]
  rfl

variable (i : SectorIn (ofProjector.{w} (identityProjector partitionFunction traceFolds B)))
  (f : ofProjector.{w} (identityProjector partitionFunction traceFolds A) ⟶ ofProjector (identityProjector
    partitionFunction traceFolds B))

theorem norm_sq_component :
    ‖i.component cylinders f‖ ^ 2 = ‖i.inclusion ≫ dagger f‖ ^ 2 * i.obj.dimension cylinders i.minimal := by
  rw [← i.rangeKet_norm cylinders]
  apply norm_sq_of_regular_square.{w} (traceFolds := traceFolds) cylinders
  · rw [rangeKet_regular, component_regular, Category.assoc, idempotent]
  · rw [rangeKet_regular, component_regular, compressed_square cylinders]

end SectorIn

namespace SectorResolution

variable (d : SectorResolution (ofProjector.{w} (identityProjector partitionFunction traceFolds B)))
  (f : ofProjector.{w} (identityProjector partitionFunction traceFolds A) ⟶ ofProjector (identityProjector
    partitionFunction traceFolds B))

theorem hsNormSq_component :
    hsNormSq cylinders f = ∑' i : d.occurrences, ENNReal.ofReal (‖i.val.component cylinders f‖ ^ 2) := by
  rw [← hsNormSq_dagger, hsNormSq, positiveTrace_square cylinders d, weightedNormSq]
  apply tsum_congr
  intro i
  rw [SectorIn.norm_sq_component, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow
    (norm_nonneg _), ofReal_norm, mul_comm]
  rfl

end SectorResolution

end Wormholes.TracePairingData.CBU
