module

public import Wormholes.BUAtomic
public import Wormholes.IntrinsicDimension

/-!
# The factor d_μ in sums over simple objects

For a copy of μ in an orthogonal decomposition, the factor multiplying
the squared norm is d_μ from (7.62). Any nonzero morphism between two
simple objects gives a unitary isomorphism after normalization. The
dimension is therefore independent of the chosen representative.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped ENNReal

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {A B : ProjectorImage bordisms partitionFunction traceFolds} {X : CBU.{w} bordisms partitionFunction
    traceFolds}
  (cylinders : bordisms.CylinderSemigroup)

set_option maxHeartbeats 500000 in
/-- A nonzero morphism between simple objects implies equality of their dimensions. -/
theorem dimension_eq_of_nonzero (hA : A.IsMinimal) (hB : B.IsMinimal)
    (f : ofProjector.{w} A ⟶ ofProjector.{w} B) (hf : f ≠ 0) :
    A.dimension cylinders hA = B.dimension cylinders hB := by
  obtain ⟨u, hu, hv⟩ := (sector_of_minimal.{w} cylinders A hA).unitary_of_nonzero
    (sector_of_minimal.{w} cylinders B hB) hf
  let v : A ⟶ B := imageCompress u
  have he : imageEmbedding.{w}.map v = u := imageMap_compress u
  have hi : v ≫ imageDagger partitionFunction traceFolds v = 𝟙 A := by
    apply (imageEmbedding.{w} (bordisms := bordisms) (partitionFunction := partitionFunction) (traceFolds :=
      traceFolds)).map_injective
    rw [Functor.map_comp, CategoryTheory.Functor.map_id, imageEmbedding_dagger, he]
    exact hu
  have hj : imageDagger partitionFunction traceFolds v ≫ v = 𝟙 B := by
    apply (imageEmbedding.{w} (bordisms := bordisms) (partitionFunction := partitionFunction) (traceFolds :=
      traceFolds)).map_injective
    rw [Functor.map_comp, CategoryTheory.Functor.map_id, imageEmbedding_dagger, he]
    exact hv
  exact ProjectorImage.dimension_iso cylinders hA hB ⟨v, imageDagger partitionFunction traceFolds v, hi, hj⟩ rfl

namespace SectorResolution

variable (d : SectorResolution X) (i : d.occurrences)

/-- The dimension of the simple summand indexed by i, viewed in ℝ≥0∞. -/
def sectorDimension : ℝ≥0∞ := ENNReal.ofReal (i.val.obj.dimension cylinders i.val.minimal)

theorem one_le_sectorDimension : 1 ≤ d.sectorDimension cylinders i :=
  ENNReal.ofReal_one.symm.le.trans (ENNReal.ofReal_le_ofReal
    (i.val.obj.dimension_ge_one cylinders i.val.minimal))

theorem sectorDimension_ne_top : d.sectorDimension cylinders i ≠ ⊤ := ENNReal.ofReal_ne_top

end SectorResolution
end Wormholes.TracePairingData.CBU
