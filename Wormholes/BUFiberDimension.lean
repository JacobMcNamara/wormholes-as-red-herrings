module

public import Wormholes.BUFiberSimple
public import Wormholes.BURepresentedDimension

/-!
# The equality dim 𝒵(μ) = d_μ

The dimension on the left is the number of basis vectors in the chosen
copy of ℂ^{d_μ}. Integrality of the dimension from (7.62) identifies this
number with the trace of the identity on μ.
-/

@[expose] public noncomputable section

open scoped ENNReal

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}

section
variable (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (cylinders :
  bordisms.CylinderSemigroup) (i : sectors.Index)

theorem extendedSector_finiteDimensional :
    FiniteDimensional ℂ (extendedSpace sectors cylinders (sector.{w} sectors i)) :=
  (extendedSectorEquiv.{w} sectors cylinders i).toLinearEquiv.finiteDimensional

theorem extendedSector_finrank :
    Module.finrank ℂ (extendedSpace sectors cylinders (sector.{w} sectors i)) = sectors.d cylinders i :=
  (extendedSectorEquiv.{w} sectors cylinders i).toLinearEquiv.finrank_eq.symm.trans
    finrank_euclideanSpace_fin

end

variable {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders :
  bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
    (H : boundaryOps.SymmetricLaws)
  (sectors : SectorRepresentatives bordisms partitionFunction traceFolds) (i : sectors.Index)

include H in
theorem sector_dimension : dimension cylinders (sector.{w} sectors i) = sectors.d cylinders i := by
  refine (dimension_sector.{w} cylinders (sectors.minimal i)).trans ?_
  change ENNReal.ofReal (sectors.sectorDimension cylinders i) = sectors.d cylinders i
  rw [← sectors.d_eq_sectorDimension cylinders (H.integralSectorDimensions sectors) i, ENNReal.ofReal_natCast]

include H in
theorem extendedSector_dimension :
    (Module.finrank ℂ (extendedSpace sectors cylinders (sector.{w} sectors i)) : ℝ≥0∞) =
      dimension cylinders (sector.{w} sectors i) := by
  rw [extendedSector_finrank, sector_dimension H sectors i]

end Wormholes.TracePairingData.CBU
