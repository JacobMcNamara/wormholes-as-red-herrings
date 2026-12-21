module

public import Wormholes.BUSectorOperators

/-!
# Orthonormality of the simple sectors

The scalar-to-identity map realizes the diagonal multiplicity as a
one-dimensional Hilbert space, canonically pointed by the identity.
All off-diagonal spaces between the chosen representatives vanish.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {X Y V : CBU.{w} bordisms partitionFunction traceFolds} (sectors : SectorRepresentatives bordisms
    partitionFunction traceFolds) (cylinders : bordisms.CylinderSemigroup)

/-- The Hilbert space of endomorphisms of a simple sector with its
distinguished unit vector. -/
def sectorScalars (μ : CBU.{w} bordisms partitionFunction traceFolds) (h : IsSector μ) :
    ℂ ≃ₗᵢ[ℂ] (multiplicity h μ).space where
  toFun c := c • (𝟙 μ : μ ⟶ μ)
  invFun f := (h.2 f).choose
  left_inv c := smul_left_injective ℂ h.1 ((h.2 (c • 𝟙 μ)).choose_spec.symm)
  right_inv f := (h.2 f).choose_spec.symm
  map_add' c d := add_smul c d (𝟙 μ)
  map_smul' c d := mul_smul c d (𝟙 μ)
  norm_map' c := by
    change ‖c • (𝟙 μ : μ ⟶ μ)‖ = ‖c‖
    rw [norm_smul, h.id_norm, mul_one]

theorem sectorScalars_one (μ : CBU.{w} bordisms partitionFunction traceFolds) (h : IsSector μ) :
    sectorScalars μ h 1 = 𝟙 μ := one_smul ℂ (𝟙 μ)

def blockDiagonal (i : sectors.Index) : ℂ ≃ₗᵢ[ℂ] sectorHilbert sectors cylinders i (sector.{w} sectors i) :=
  sectorScalars _ (sector_simple sectors cylinders i)

theorem blockOffDiagonal {i j : sectors.Index} (h : i ≠ j) :
    Subsingleton (sectorHilbert sectors cylinders i (sector.{w} sectors j)) :=
  ⟨fun f g => (sector_orthogonal sectors h f).trans (sector_orthogonal sectors h g).symm⟩

end Wormholes.TracePairingData.CBU
