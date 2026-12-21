module

public import Wormholes.SectorInclusions
public import Wormholes.SectorDecomposition

/-!
# From projectors to a decomposition into μ-sectors

Each minimal projector in the decomposition of P gives one
summand μₚ of im(P). Its inclusion is an isometry. Taking its
adjoint gives the projection of im(P) onto μₚ, as in (7.39).
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.SectorRepresentatives.Resolution

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {traceFolds : bordisms.TraceFolds} {partitionFunction : PartitionFunction reflection}
  {sectors : SectorRepresentatives bordisms partitionFunction traceFolds}
    {Y : ProjectorImage bordisms partitionFunction traceFolds} (resolution : sectors.Resolution Y)

/-- Write the orthogonal decomposition as a finite direct sum of simple representatives. -/
def decomposition : sectors.SectorDecomposition Y where
  Index := resolution.pieces
  finite := inferInstance
  sectorIndex := resolution.label
  incl := resolution.incl
  retr := resolution.retr
  retr_eq_dagger := resolution.retr_eq_dagger
  incl_retr := resolution.incl_retr
  incl_retr_zero := resolution.incl_retr_zero
  total_id := resolution.total_id

@[simp]
theorem decomposition_sector (p : resolution.pieces) : resolution.decomposition.sectorIndex p =
    resolution.label p := rfl

@[simp]
theorem decomposition_incl (p : resolution.pieces) : resolution.decomposition.incl p = resolution.incl p := rfl

@[simp]
theorem decomposition_retr (p : resolution.pieces) : resolution.decomposition.retr p = resolution.retr p := rfl

end Wormholes.TracePairingData.SectorRepresentatives.Resolution
