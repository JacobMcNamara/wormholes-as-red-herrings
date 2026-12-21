module

public import Wormholes.SectorResolution
public import Wormholes.ProjectorProduct
public import Wormholes.HSProjectorRank

/-!
# The dimension of μ ⊔ ν

Apply d_X = tr(1_X) from (7.62) to the decomposition (8.12).
Multiplicativity and additivity of the trace give
d_μ d_ν = ∑_ρ N_{μν}^ρ d_ρ. This calculation precedes construction
of the fiber functor.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped Classical

namespace Wormholes.TracePairingData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {traceFolds : bordisms.TraceFolds} {partitionFunction : PartitionFunction reflection}
  (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (cylinders :
    bordisms.CylinderSemigroup)

namespace SectorRepresentatives

variable {disjointUnion : bordisms.TensorData} (partialComposition : disjointUnion.PartialComposition)
  (hL : partialComposition.Gluing)

/-- Product in the projection category, constructed before a fiber functor. -/
def fusionObject (i j : sectors.Index) : ProjectorImage bordisms partitionFunction traceFolds where
  obj := disjointUnion.obj (sectors.rep i).obj (sectors.rep j).obj
  projector := partialComposition.product partitionFunction (sectors.rep i).projector (sectors.rep j).projector
  isProjector := partialComposition.product_isProjector partitionFunction traceFolds cylinders hL
    (sectors.rep i).isProjector (sectors.rep j).isProjector

theorem fusion_representative (i j : sectors.Index) :
    ∃ a : bordisms.HSHom partitionFunction (sectors.fusionObject cylinders partialComposition hL i j).obj
      (sectors.fusionObject cylinders partialComposition hL i j).obj,
      regularL partitionFunction traceFolds a = (sectors.fusionObject cylinders partialComposition hL i
        j).projector ∧
      ‖a‖ ^ 2 = sectors.sectorDimension cylinders i * sectors.sectorDimension cylinders j := by
  obtain ⟨a, ha⟩ := minimal_is_hilbertSchmidt partitionFunction traceFolds cylinders (sectors.minimal i)
  obtain ⟨b, hb⟩ := minimal_is_hilbertSchmidt partitionFunction traceFolds cylinders (sectors.minimal j)
  refine ⟨disjointUnion.tensor partitionFunction _ _ _ _ a b, partialComposition.product_represented
    partitionFunction traceFolds hL a b ha hb, ?_⟩
  rw [sectorDimension, sectorDimension, (sectors.rep i).dimension_eq cylinders _ _ ha,
    (sectors.rep j).dimension_eq cylinders _ _ hb]
  exact TensorData.PartialComposition.tensor_representative_norm_sq (disjointUnion :=
    disjointUnion) partitionFunction a b

/-- Choose a finite resolution of each product. -/
def fusion (i j : sectors.Index) : sectors.Resolution (sectors.fusionObject cylinders partialComposition hL
    i j) :=
  Classical.choice (sectors.exists_resolution _ _ (sectors.fusion_representative cylinders partialComposition
    hL i j).choose_spec.1)

theorem fusion_dimension (i j : sectors.Index)
    (resolution : sectors.Resolution (sectors.fusionObject cylinders partialComposition hL i j)) :
    sectors.sectorDimension cylinders i * sectors.sectorDimension cylinders j = ∑ p : resolution.pieces,
      sectors.sectorDimension cylinders (resolution.label p) := by
  obtain ⟨a, ha, he⟩ := sectors.fusion_representative cylinders partialComposition hL i j
  exact he.symm.trans (resolution.sum_sectorDimensions cylinders a ha).symm

/-- The coefficient of d_ρ is the fusion coefficient N_{μν}^ρ, the
multiplicity of ρ in the orthogonal decomposition of μ ⊔ ν. -/
theorem fusion_multiplicity (i j : sectors.Index)
    (resolution : sectors.Resolution (sectors.fusionObject cylinders partialComposition hL i j)) :
    sectors.sectorDimension cylinders i * sectors.sectorDimension cylinders j =
      ∑ k ∈ resolution.support, (resolution.multiplicity k : ℝ) * sectors.sectorDimension cylinders k := by
  rw [resolution.sum_multiplicity (sectors.sectorDimension cylinders)]
  exact sectors.fusion_dimension cylinders partialComposition hL i j resolution

end SectorRepresentatives

namespace Realization
variable {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders :
  bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {identities : AnalyticData kets}
    (𝒵 : Realization identities partitionFunction)

/-- When a realization exists, its sector ranks are forced. -/
theorem sectorDimension_eq_finrank (sectors : SectorRepresentatives bordisms partitionFunction
    identities.traceFolds) (i : sectors.Index) :
    sectors.sectorDimension cylinders i = (Module.finrank ℂ (𝒵.sectorFiber sectors i) : ℝ) := by
  obtain ⟨a, ha⟩ := minimal_is_hilbertSchmidt partitionFunction identities.traceFolds cylinders
    (sectors.minimal i)
  rw [SectorRepresentatives.sectorDimension, (sectors.rep i).dimension_eq cylinders _ a ha]
  exact EuclideanEvolution.hsNormSq_eq_rank 𝒵.presentation (sectors.rep i).isProjector ha

end Realization
end Wormholes.TracePairingData
