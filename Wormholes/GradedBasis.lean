module

public import Wormholes.SectorInsertionBases
public import Wormholes.InsertionCoordinates
public import Wormholes.PowerExchange
public import Wormholes.UnitExchangeEquations

/-!
# Simultaneous signs, coordinate probes and complete bases
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds}


open CategoryTheory Matrix
open scoped Kronecker
open scoped Classical

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)
    (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)


open MorphismDiagrams

namespace SectorInsertions
variable {symmetricLaws sectors} {s r : Finset sectors.Index} (insertions₁ : symmetricLaws.SectorInsertions
  sectors s) (insertions₂ : symmetricLaws.SectorInsertions sectors r)

/-- Insertions of standard basis vectors, with orthogonality,
completeness and the exchange sign (−1)^{F_μ F_ν}. -/
structure GradedBasis (twistLaws : boundaryOps.TwistLaws) : Prop where
  orthonormal : insertions₁.HasOrthonormalInsertions
  single : ∀ i (hi : i ∈ s) (c : FiberIndex cylinders sectors i),
    (insertions₁.action i hi (Pi.single c 1)).SingleCoord
  exchanges : ∀ i (hi : i ∈ s) j (hj : j ∈ s) (c : FiberIndex cylinders sectors i)
    (d : FiberIndex cylinders sectors j),
    (insertions₁.action i hi (Pi.single c 1)).Exchanges (repHSProjector cylinders sectors i)
      (insertions₁.action j hj (Pi.single d 1)) (repHSProjector cylinders sectors j)
        (symmetricLaws.exchangeSign sectors twistLaws i j)

/-- A sign on old labels, one for each potential new sector. Its ratio under an
old insertion specifies exactly how to commute the new letter past that insertion. -/
structure PhaseRule (twistLaws : boundaryOps.TwistLaws) where
  value : sectors.Index → insertions₁.Label → ℂ
  sq : ∀ j a, value j a ^ 2 = 1
  preserves : ∀ j, insertions₁.diagrams.Preserves (value j)
  shift : ∀ j i (hi : i ∈ s) (c : FiberIndex cylinders sectors i) a,
    value j ((insertions₁.action i hi (Pi.single c 1)).withFactor a) = symmetricLaws.exchangeSign sectors
      twistLaws i j * value j a

theorem graded_restrict {twistLaws : boundaryOps.TwistLaws} (h : r ⊆ s)
    (ha : insertions₁.GradedBasis twistLaws) :
    (insertions₁.restrict h).GradedBasis twistLaws where
  orthonormal := insertions₁.orthonormal_restrict h ha.orthonormal
  single i hi := ha.single i (h hi)
  exchanges i hi j hj := ha.exchanges i (h hi) j (h hj)

end SectorInsertions

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
