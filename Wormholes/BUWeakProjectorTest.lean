module

public import Wormholes.BUSectorParseval
public import Mathlib.Analysis.Real.Sqrt

/-!
# Testing weak-star null projections on a simple sector

For a fixed arrow from a simple sector the square of its norm after
projection is the norm of a single scalar matrix coefficient. Thus
weak-star convergence to zero of projections implies norm convergence
to zero after composition with this arrow.
-/

@[expose] public noncomputable section

open CategoryTheory Filter
open scoped Topology

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {μ X : CBU.{w} bordisms partitionFunction traceFolds} (hμ : IsSector μ) (b : μ ⟶ X)

theorem norm_sq_comp_projection (p : X ⟶ X) (hIdem : p ≫ p = p) (hSelf : dagger p = p) :
    ‖b ≫ p‖ ^ 2 = ‖sectorCoeff hμ b b p‖ := by
  rw [← cstar_identity, dagger_comp, hSelf, ← Category.assoc, Category.assoc b p p,
    hIdem, sectorGram_spec hμ b (b ≫ p), norm_smul, hμ.id_norm, mul_one, sectorCoeff_apply]

include hμ in
theorem tendsto_norm_comp_projection {α : Type*} {ℓ : Filter α} (p : α → (X ⟶ X))
    (hIdem : ∀ i, p i ≫ p i = p i) (hSelf : ∀ i, dagger (p i) = p i)
    (hp : Tendsto (fun i => weak (p i)) ℓ (𝓝 (weak (0 : X ⟶ X)))) :
    Tendsto (fun i => ‖b ≫ p i‖) ℓ (𝓝 0) := by
  have ht := (sectorCoeff_continuous hμ b b).continuousAt.tendsto.comp hp
  have hs : Tendsto (fun i => ‖b ≫ p i‖ ^ 2) ℓ (𝓝 0) := by
    have he (i : α) := norm_sq_comp_projection hμ b (p i) (hIdem i) (hSelf i)
    simp_rw [he]
    simpa only [Function.comp_def, fromWeak_weak, map_zero, norm_zero] using ht.norm
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs.sqrt

end Wormholes.TracePairingData.CBU
