module
public import Wormholes.SectorDirectSumUnitary
public import Wormholes.SectorTests

/-!
# Unitaries on the fibers of μ-sectors

Write ℋ̃_B = ⨁_μ ℋ_B^μ ⊗ 𝒵(μ) as in (9.10). The first factor
is determined by ζ. The second is the finite-dimensional space
`sectorFiber`. To find the isomorphism of Theorem 1.1(b) we need
a family g_μ on the second factors that satisfies the unit, parity
and tensor equations. This file writes those equations on vectors.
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


/-- 𝒵(μ) in (9.9), realized as the image of the minimal projector
representing μ under this QFT. An orthonormal basis would identify it with ℂ^{d_μ}. -/
abbrev sectorFiber (μ : sectors.Index) := imageHilbert 𝒵₁.presentation (sectors.rep μ)

theorem sector_finite (i : sectors.Index) : FiniteDimensional ℂ (𝒵₁.sectorFiber sectors i) :=
  finiteDimensional_projSpace_lift_of_minimal 𝒵₁.presentation (sectors.minimal i)

/-- The unitaries g_μ in (9.12), before imposing that equation. -/
abbrev SectorUnitaries := UnitariesOnImages 𝒵₁.presentation 𝒵₂.presentation sectors

abbrev FiniteSectorUnitaries (s : Finset sectors.Index) :=
  ∀ i : s, 𝒵₁.sectorFiber sectors i.val ≃ₗᵢ[ℂ] 𝒵₂.sectorFiber sectors i.val

def extendSectorUnitaries (s : Finset sectors.Index) (v : 𝒵₁.FiniteSectorUnitaries 𝒵₂ sectors s) :
    𝒵₁.SectorUnitaries 𝒵₂ sectors := by
  classical
  exact fun i => if hi : i ∈ s then v ⟨i,hi⟩ else chooseUnitaries 𝒵₁.presentation 𝒵₂.presentation sectors i

theorem extendSectorUnitaries_apply (s : Finset sectors.Index) (v : 𝒵₁.FiniteSectorUnitaries 𝒵₂ sectors s)
    (i : sectors.Index) (hi : i ∈ s) : 𝒵₁.extendSectorUnitaries 𝒵₂ sectors s v i = v ⟨i,hi⟩ := by
  classical
  simp only [extendSectorUnitaries, dite_eq_left hi]

abbrev inducedUnitary (g : 𝒵₁.SectorUnitaries 𝒵₂ sectors) := directSumUnitary 𝒵₁.presentation 𝒵₂.presentation
    sectors g

/-- One parity or tensor equation on the induced maps on ℋ̃. -/
def sectorEquation (g : 𝒵₁.SectorUnitaries 𝒵₂ sectors) : 𝒵₁.CompatibilityEquation → Prop
  | .parity A x => 𝒵₁.inducedUnitary 𝒵₂ sectors g A ((𝒵₁.gradedTensor.grade A).parity x) =
      (𝒵₂.gradedTensor.grade A).parity (𝒵₁.inducedUnitary 𝒵₂ sectors g A x)
  | .tensor A B x y => 𝒵₁.inducedUnitary 𝒵₂ sectors g (disjointUnion.obj A B) (𝒵₁.gradedTensor.pure A B x y) =
      𝒵₂.gradedTensor.pure A B (𝒵₁.inducedUnitary 𝒵₂ sectors g A x) (𝒵₁.inducedUnitary 𝒵₂ sectors g B y)

abbrev FiniteEquations := Finset {i : 𝒵₁.CompatibilityEquation // 𝒵₁.OnMinimalImages i}

/-- The unit equation together with the specified finite set of parity and tensor equations. -/
def sectorEquations (s : 𝒵₁.FiniteEquations) (g : 𝒵₁.SectorUnitaries 𝒵₂ sectors) : Prop :=
  𝒵₁.inducedUnitary 𝒵₂ sectors g spatial.empty 𝒵₁.evolution.one = 𝒵₂.evolution.one ∧
    ∀ i ∈ s, 𝒵₁.sectorEquation 𝒵₂ sectors g i.val

def unitaryIntertwinerOfSectors (g : 𝒵₁.SectorUnitaries 𝒵₂ sectors)
    (h : 𝒵₁.inducedUnitary 𝒵₂ sectors g spatial.empty 𝒵₁.evolution.one = 𝒵₂.evolution.one) :
      𝒵₁.evolution.UnitaryIntertwiner 𝒵₂.evolution :=
  ⟨𝒵₁.inducedUnitary 𝒵₂ sectors g, h, directSumUnitary_natural 𝒵₁.presentation 𝒵₂.presentation sectors g⟩

theorem satisfies_unitaryIntertwinerOfSectors (g : 𝒵₁.SectorUnitaries 𝒵₂ sectors)
    (h : 𝒵₁.inducedUnitary 𝒵₂ sectors g spatial.empty 𝒵₁.evolution.one = 𝒵₂.evolution.one)
      (t : 𝒵₁.CompatibilityEquation) :
    𝒵₁.satisfies 𝒵₂ (𝒵₁.unitaryIntertwinerOfSectors 𝒵₂ sectors g h) t ↔ 𝒵₁.sectorEquation 𝒵₂ sectors g t := by
  cases t <;> exact Iff.rfl

end Realization
end Wormholes.TracePairingData
