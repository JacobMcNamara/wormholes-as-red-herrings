module

public import Wormholes.RecoverSectorUnitaries

/-!
# The Hartle–Hawking object and the unit equation

By multiplicativity of ζ, the identity on ∅ is a minimal projector.
Its image is the Hartle–Hawking object μ = ∅ of (7.59). Applying
the fiber functor 𝒵 gives 𝒵(∅) ≃ ℋ̃_∅ ≃ ℂ. In the description
of a unitary isomorphism by (9.12), preservation of 1 in (4.9)
fixes the component on this one-dimensional space.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData

universe h h'

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}

/-- The empty boundary is simple in the projection category. -/
theorem SpatialData.empty_isMinimal (spatial : bordisms.SpatialData) (partitionFunction :
    PartitionFunction reflection)
    (traceFolds : bordisms.TraceFolds) : (identityProjector partitionFunction traceFolds
      spatial.empty).IsMinimal := by
  refine ⟨(identityProjector partitionFunction traceFolds spatial.empty).isProjector, ?_, ?_⟩
  · intro h
    have hz : spatial.emptyKet partitionFunction = 0 := DFunLike.congr_fun (congrFun h spatial.empty)
      (spatial.emptyKet partitionFunction)
    have hn := spatial.emptyKet_norm partitionFunction
    rw [hz, norm_zero] at hn
    exact zero_ne_one hn
  · intro p hp _ hne
    obtain ⟨c, hc, _⟩ := spatial.unit_endomorphism_scalar partitionFunction traceFolds hp.mem
    have hid : c • p = p := by
      funext A
      apply ContinuousLinearMap.ext
      intro x
      exact (DFunLike.congr_fun (hc A) (p A x)).symm.trans (hp.idem A x)
    have hc1 : c = 1 := smul_left_injective ℂ hne (hid.trans (one_smul ℂ p).symm)
    subst c
    funext A
    exact (hc A).trans (one_smul ℂ _)

namespace SectorRepresentatives

variable (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (spatial : bordisms.SpatialData)

/-- The index representing the Hartle–Hawking object ∅ in the sum over μ. -/
def unitIndex : sectors.Index :=
  Classical.choose (sectors.covers _ (spatial.empty_isMinimal partitionFunction traceFolds))

/-- A chosen unitary isomorphism from the unit representative to the empty boundary. -/
def unitIso : sectors.rep (sectors.unitIndex spatial) ≅ identityProjector partitionFunction traceFolds
    spatial.empty :=
  Classical.choose (Classical.choose_spec (sectors.covers _ (spatial.empty_isMinimal partitionFunction
    traceFolds)))

theorem unitIso_inv :
    (sectors.unitIso spatial).inv = imageDagger partitionFunction traceFolds (sectors.unitIso spatial).hom :=
  Classical.choose_spec (Classical.choose_spec (sectors.covers _ (spatial.empty_isMinimal partitionFunction
    traceFolds)))

end SectorRepresentatives

namespace Realization

open EuclideanEvolution

variable {identities : AnalyticData kets} (𝒵₁ : Realization.{h} identities partitionFunction)
  (𝒵₂ : Realization.{h'} identities partitionFunction)
  (sectors : SectorRepresentatives bordisms partitionFunction identities.traceFolds)

/-- Use the chosen representative of μ = ∅ to identify 𝒵(∅) with ℋ̃_∅. -/
def fiberAtEmptyUnitary : 𝒵₁.sectorFiber sectors (sectors.unitIndex spatial) ≃ₗᵢ[ℂ] 𝒵₁.evolution.stateSpace
    spatial.empty :=
  (imageActionUnitary 𝒵₁.presentation (sectors.unitIso spatial) (sectors.unitIso_inv spatial)).trans
    (imageOfIdentityUnitary identities.traceFolds 𝒵₁.presentation spatial.empty)

/-- The unitary at the empty boundary acts on 𝒵(∅) by its component at μ = ∅. -/
theorem inducedUnitary_fiberAtEmptyUnitary (g : 𝒵₁.SectorUnitaries 𝒵₂ sectors) (x : 𝒵₁.sectorFiber sectors
    (sectors.unitIndex spatial)) :
    𝒵₁.inducedUnitary 𝒵₂ sectors g spatial.empty (𝒵₁.fiberAtEmptyUnitary sectors x) =
      𝒵₂.fiberAtEmptyUnitary sectors (g (sectors.unitIndex spatial) x) :=
  directSumUnitary_imageVector 𝒵₁.presentation 𝒵₂.presentation sectors g spatial.empty
    ⟨sectors.unitIndex spatial, (sectors.unitIso spatial).hom, x⟩

/-- Two assemblies agree at the empty boundary exactly when their unit blocks agree. -/
theorem inducedUnitary_empty_eq_iff (g g' : 𝒵₁.SectorUnitaries 𝒵₂ sectors) :
    𝒵₁.inducedUnitary 𝒵₂ sectors g spatial.empty = 𝒵₁.inducedUnitary 𝒵₂ sectors g' spatial.empty ↔
      g (sectors.unitIndex spatial) = g' (sectors.unitIndex spatial) := by
  constructor
  · intro h
    apply LinearIsometryEquiv.ext
    intro x
    apply (𝒵₂.fiberAtEmptyUnitary sectors).injective
    rw [← 𝒵₁.inducedUnitary_fiberAtEmptyUnitary 𝒵₂ sectors g, ← 𝒵₁.inducedUnitary_fiberAtEmptyUnitary 𝒵₂
      sectors g', h]
  · intro h
    apply LinearIsometryEquiv.ext
    intro x
    obtain ⟨y, rfl⟩ := (𝒵₁.fiberAtEmptyUnitary sectors).surjective x
    rw [𝒵₁.inducedUnitary_fiberAtEmptyUnitary 𝒵₂ sectors g, 𝒵₁.inducedUnitary_fiberAtEmptyUnitary 𝒵₂ sectors
      g', h]

/-- The comparison preserves 1 ∈ ℂ precisely when its component on
the ∅-sector agrees with that of the given unitary intertwiner. -/
theorem inducedUnitary_preservesUnit_iff (u : 𝒵₁.evolution.UnitaryIntertwiner 𝒵₂.evolution)
    (g : 𝒵₁.SectorUnitaries 𝒵₂ sectors) :
    𝒵₁.inducedUnitary 𝒵₂ sectors g spatial.empty 𝒵₁.evolution.one = 𝒵₂.evolution.one ↔
      g (sectors.unitIndex spatial) = 𝒵₁.sectorUnitariesOf 𝒵₂ sectors u (sectors.unitIndex spatial) := by
  rw [← 𝒵₁.inducedUnitary_empty_eq_iff 𝒵₂ sectors g (𝒵₁.sectorUnitariesOf 𝒵₂ sectors u)]
  constructor
  · intro h
    apply LinearIsometryEquiv.ext
    intro x
    rw [𝒵₁.directSumUnitary_sectorUnitariesOf 𝒵₂ sectors u, ← 𝒵₁.evolution.empty_eq_smul_one x, map_smul,
      map_smul,
      h, u.preservesUnit]
  · intro h
    rw [h, 𝒵₁.directSumUnitary_sectorUnitariesOf 𝒵₂ sectors u, u.preservesUnit]

end Realization
end Wormholes.TracePairingData
