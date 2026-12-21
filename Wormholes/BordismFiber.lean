module

public import Wormholes.BUFiberRestriction
public import Wormholes.BordismReconstruction

/-!
# A fiber functor on 𝒞_BU and its restriction to bordisms

Choose one family of tensorators on the μ-sectors satisfying
the coherence diagrams for (9.11). Extend it to all objects of
𝒞_BU. Restricting the fiber functor along Bord_d^𝓧 → 𝒞_BU
gives a QFT with partition function ζ. By Theorem 1.1(b) every
other such QFT is unitarily isomorphic to this restriction.
The size of direct sums and the universe of the Hilbert spaces
of the other QFT are independent.
-/

@[expose] public noncomputable section

namespace Wormholes.Bordisms.Diagrams

open TracePairingData
universe w h u v r a i

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 80000

variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]
  {bordisms : Bordisms.{u,v,r} Closed Obj} {cylinders : bordisms.Cylinders}
  [TopologicalSpace Closed] {ht : cylinders.Thermal} {conjugation : Conjugation cylinders}
  {boundaryOps : BoundaryOps.{i} (cylinders.ketBordisms ht conjugation)}
  {boundaryGeometry : boundaryOps.BoundaryGeometry.{a}} (Y : Diagrams boundaryGeometry)
  (partitionFunction : PartitionFunction bordisms.reflection)

/-- The W*-Cauchy completion of the regular double commutant. -/
abbrev BabyUniverse := CBU.{w} bordisms.tracePairingData partitionFunction
    Y.laws.toGluingIdentities.presentation.traceFolds

/-- Represent each μ-sector by the image of a minimal projector. -/
def sectors := sectorRepresentatives partitionFunction Y.laws.toGluingIdentities.presentation.traceFolds
    (cylinders.collars ht)

/-- One fiber functor 𝒵 as in (9.3) and the comparison of its
restriction (9.4) with every QFT of partition function ζ. -/
def FiberRealization : Prop :=
  ∃ φ : Y.laws.TensoratorMatrices (Y.sectors partitionFunction), CBU.ExtendedCoherence.{w} Y.laws
    boundaryGeometry (Y.sectors partitionFunction) φ ∧
    (∃ 𝒵 : FunctorialQFT.{max v r} boundaryOps partitionFunction,
      Nonempty (CBU.FiberRestriction.{w} Y.laws boundaryGeometry (Y.sectors partitionFunction) φ 𝒵)) ∧
    ∀ 𝒵' : FunctorialQFT.{h} boundaryOps partitionFunction, Nonempty (CBU.FiberRestriction.{w} Y.laws
      boundaryGeometry (Y.sectors partitionFunction) φ 𝒵')

/-- Choose the tensorators φ^𝒵_{μν} from (9.11) and use them in
(9.10). The resulting QFT Q is the restriction of 𝒵 to bordisms.
Apply (b) to Q and each Q' with partition function ζ. -/
theorem fiberRealization : Y.FiberRealization.{w,h} partitionFunction := by
  let W := Y.sectors partitionFunction
  obtain ⟨φ,hφ,coh⟩ := CBU.exists_extendedCoherence.{w} Y.laws boundaryGeometry W Y.dualityOnCylinderPairs
  let Q := (Y.laws.fiberTheory W boundaryGeometry.unitorLaws boundaryGeometry.twistLaws φ
    hφ).toQFTWithBilinearTensorMap.toFunctorialQFT
  let e := CBU.restriction.{w} Y.laws boundaryGeometry W φ hφ
  refine ⟨φ,coh,⟨Q,⟨e⟩⟩,fun Q' => ?_⟩
  obtain ⟨i⟩ := Y.uniqueness Q Q'
  exact ⟨e.trans i⟩

end Wormholes.Bordisms.Diagrams
