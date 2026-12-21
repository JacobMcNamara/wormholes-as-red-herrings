module

public import Wormholes.BUSectorParseval

/-!
# Norms in an orthogonal sector resolution

Apply the diagonal Parseval formula to obtain a sum of nonnegative
squared norms, indexed by the actual occurrences of the sectors.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {μ X : CBU.{w} bordisms partitionFunction traceFolds}

/-- The isometric inclusion of a nonzero sector has norm one. -/
theorem SectorIn.enorm_ι (cylinders : bordisms.CylinderSemigroup) (v : SectorIn X) : ‖v.inclusion‖ₑ = 1 := by
  have hs := cstar_identity v.inclusion
  rw [v.isometry, (sector_of_minimal.{w} cylinders v.obj v.minimal).id_norm] at hs
  have hn : ‖v.inclusion‖ = 1 := by nlinarith [norm_nonneg v.inclusion]
  rw [← ofReal_norm, hn, ENNReal.ofReal_one]

/-- The squared norms of the components of an arrow out of a sector sum to
the squared norm of the arrow, even for infinite multiplicities. -/
theorem SectorResolution.parseval_norm (h : IsSector μ) (d : SectorResolution X) (a : μ ⟶ X) :
    (∑' i : d.occurrences, ‖a ≫ dagger i.val.inclusion‖ₑ ^ 2) = ‖a‖ₑ ^ 2 := by
  have hs : HasSum (fun i : d.occurrences => ‖a ≫ dagger i.val.inclusion‖ ^ 2) (‖a‖ ^ 2) := by
    apply Complex.hasSum_ofReal.mp
    simpa only [sectorGram_self] using d.parseval h a a
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← hs.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs.summable]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

end Wormholes.TracePairingData.CBU
