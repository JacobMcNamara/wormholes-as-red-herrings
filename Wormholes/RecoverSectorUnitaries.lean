module
public import Wormholes.SectorUnitaries
public import Wormholes.IntertwinerRestriction

/-!
# Recovering the unitaries g_μ from naturality

A unitary intertwiner on the extended Hilbert spaces restricts to
unitaries on the images of the chosen minimal projectors. We prove
that the direct sum of id ⊗ g_μ in (9.10) recovers the original
intertwiner. Hence it is enough to solve the equations for the g_μ.
-/
@[expose] public noncomputable section
namespace Wormholes.TracePairingData
universe h h'
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}

namespace Realization
variable {identities : AnalyticData kets} (𝒵₁ : Realization.{h} identities partitionFunction)
  (𝒵₂ : Realization.{h'} identities partitionFunction)

variable (sectors : SectorRepresentatives bordisms partitionFunction identities.traceFolds)
open EuclideanEvolution


def sectorUnitariesOf (u : 𝒵₁.evolution.UnitaryIntertwiner 𝒵₂.evolution) : 𝒵₁.SectorUnitaries 𝒵₂ sectors :=
  fun i => u.block 𝒵₁.presentation 𝒵₂.presentation (sectors.rep i)

theorem directSumUnitary_sectorUnitariesOf (u : 𝒵₁.evolution.UnitaryIntertwiner 𝒵₂.evolution) (A : Obj)
    (x : 𝒵₁.evolution.stateSpace A) :
    𝒵₁.inducedUnitary 𝒵₂ sectors (𝒵₁.sectorUnitariesOf 𝒵₂ sectors u) A x = u.app A x := by
  have h : (𝒵₁.inducedUnitary 𝒵₂ sectors (𝒵₁.sectorUnitariesOf 𝒵₂ sectors u)
    A).toContinuousLinearEquiv.toContinuousLinearMap =
      (u.app A).toContinuousLinearEquiv.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.mpr
      (imageVector_dense 𝒵₁.presentation sectors A))
    rintro _ ⟨v,rfl⟩
    exact (directSumUnitary_imageVector 𝒵₁.presentation 𝒵₂.presentation sectors (𝒵₁.sectorUnitariesOf 𝒵₂
      sectors u) A v).trans
      (u.imageVector_eq 𝒵₁.presentation 𝒵₂.presentation sectors.rep A v).symm
  exact DFunLike.congr_fun h x

theorem sectorEquation_sectorUnitariesOf (u : 𝒵₁.evolution.UnitaryIntertwiner 𝒵₂.evolution)
    (t : 𝒵₁.CompatibilityEquation) :
    𝒵₁.sectorEquation 𝒵₂ sectors (𝒵₁.sectorUnitariesOf 𝒵₂ sectors u) t ↔ 𝒵₁.satisfies 𝒵₂ u t := by
  cases t <;> simp only [sectorEquation, satisfies, directSumUnitary_sectorUnitariesOf]

theorem constraints_sectorUnitariesOf (u : 𝒵₁.evolution.UnitaryIntertwiner 𝒵₂.evolution) (s : 𝒵₁.FiniteEquations)
    (h : ∀ i ∈ s, 𝒵₁.satisfies 𝒵₂ u i.val) :
    𝒵₁.sectorEquations 𝒵₂ sectors s (𝒵₁.sectorUnitariesOf 𝒵₂ sectors u) := by
  refine ⟨(𝒵₁.directSumUnitary_sectorUnitariesOf 𝒵₂ sectors u _ _).trans u.preservesUnit, fun i hi => ?_⟩
  exact (𝒵₁.sectorEquation_sectorUnitariesOf 𝒵₂ sectors u i.val).mpr (h i hi)

theorem finiteCompatibility_iff_blocks :
    𝒵₁.FinitelyCompatible 𝒵₂ ↔ ∀ s, ∃ g, 𝒵₁.sectorEquations 𝒵₂ sectors s g := by
  constructor
  · intro h s
    obtain ⟨u, hu⟩ := h s
    exact ⟨_, 𝒵₁.constraints_sectorUnitariesOf 𝒵₂ sectors u s hu⟩
  · intro h s
    obtain ⟨g, hv, ht⟩ := h s
    exact ⟨𝒵₁.unitaryIntertwinerOfSectors 𝒵₂ sectors g hv, fun i hi =>
      (𝒵₁.satisfies_unitaryIntertwinerOfSectors 𝒵₂ sectors g hv i.val).mpr (ht i hi)⟩

end Realization
end Wormholes.TracePairingData
