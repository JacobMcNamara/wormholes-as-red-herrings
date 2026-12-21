module

public import Wormholes.DualParity

/-!
# The sector corresponding to the dual of a simple object

Choose an index for the dual of μ and a unitary identification
of its representative with this dual. The dimension d_μ and the
fermion parity are unchanged on passage to the dual.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.BoundaryOps.SymmetricLaws

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {traceFolds : bordisms.TraceFolds}
  {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws) (sectors :
    SectorRepresentatives bordisms partitionFunction traceFolds)

/-- The index of the simple object dual to μ. -/
def dualSectorIndex (i : sectors.Index) : sectors.Index :=
  (sectors.covers _ (symmetricLaws.dual_sector (repHSProjector cylinders sectors i) (sectors.minimal i))).choose

/-- Identify the chosen representative with the dual of μ. -/
def dualSectorIso (i : sectors.Index) :
    sectors.rep (symmetricLaws.dualSectorIndex sectors i) ≅ symmetricLaws.dualObj (repHSProjector cylinders
      sectors i) :=
  (sectors.covers _ (symmetricLaws.dual_sector (repHSProjector cylinders sectors i)
    (sectors.minimal i))).choose_spec.choose

theorem dualSectorIso_unitary (i : sectors.Index) :
    (symmetricLaws.dualSectorIso sectors i).inv = imageDagger partitionFunction traceFolds
      (symmetricLaws.dualSectorIso sectors i).hom :=
  (sectors.covers _ (symmetricLaws.dual_sector (repHSProjector cylinders sectors i)
    (sectors.minimal i))).choose_spec.choose_spec

/-- Passing to the chosen dual label preserves its integer dimension. -/
theorem dualSectorIndex_size (i : sectors.Index) :
    sectors.d cylinders (symmetricLaws.dualSectorIndex sectors i) = sectors.d cylinders i := by
  unfold SectorRepresentatives.d
  apply congrArg Nat.floor
  change (sectors.rep (symmetricLaws.dualSectorIndex sectors i)).dimension cylinders (sectors.minimal _) =
    (sectors.rep i).dimension cylinders (sectors.minimal i)
  exact (ProjectorImage.dimension_iso cylinders (sectors.minimal _)
    (symmetricLaws.dual_sector (repHSProjector cylinders sectors i) (sectors.minimal i))
    (symmetricLaws.dualSectorIso sectors i) (symmetricLaws.dualSectorIso_unitary sectors i)).trans
    (symmetricLaws.dual_dimension (repHSProjector cylinders sectors i) (sectors.minimal i))

/-- Passing to the chosen dual label preserves its intrinsic twist sign. -/
theorem dualSectorIndex_sign (twistLaws : boundaryOps.TwistLaws) (i : sectors.Index) :
    symmetricLaws.sign twistLaws sectors (symmetricLaws.dualSectorIndex sectors i) =
      symmetricLaws.sign twistLaws sectors i := by
  exact (symmetricLaws.ketBoundaryIsos.intrinsicTwistScalar_iso partitionFunction symmetricLaws.glue traceFolds
    symmetricLaws.swaps.invol twistLaws.natural
    (sectors.minimal _) (symmetricLaws.dual_sector (repHSProjector cylinders sectors i) (sectors.minimal i))
    (symmetricLaws.dualSectorIso sectors i)).trans
    (symmetricLaws.dual_parity (repHSProjector cylinders sectors i) twistLaws (sectors.minimal i))

end Wormholes.TracePairingData.BoundaryOps.SymmetricLaws
