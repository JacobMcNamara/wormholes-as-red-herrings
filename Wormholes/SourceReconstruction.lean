module

public import Wormholes.FiberTheory
public import Wormholes.SourcePentagon
public import Wormholes.SourceHexagon
public import Wormholes.SourcePresentation

/-!
# The three reconstruction statements from gluing identities
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
universe u₀ v₀ w₀ r₀ h h'
variable {Closed : Type u₀} {Obj : Type v₀} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData.{u₀,v₀,w₀} Closed Obj} {bordisms : TracePairingData.{u₀,v₀,w₀,r₀} reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders}

open CategoryTheory Matrix
open scoped Kronecker
open scoped Classical

namespace BoundaryOps.SymmetricLaws
variable {boundaryOps : BoundaryOps kets} (symmetricLaws : boundaryOps.SymmetricLaws)

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 800000

variable (partitionFunction : PartitionFunction reflection) (unitorLaws : boundaryOps.UnitorLaws)
  (twistLaws : boundaryOps.TwistLaws) (tri : boundaryOps.Triangles)
  (hi : ∀ A B, boundaryOps.comp (boundaryOps.swap B A) (boundaryOps.swap A B) = boundaryOps.ident
    (disjointUnion.obj A B))
  (hs : ∀ A B C, symmetricLaws.ketBoundaryIsos.DualityOnCylinderPairs A B C)
  (hp : boundaryOps.Pentagon) (hh : boundaryOps.Hexagon)

include symmetricLaws unitorLaws twistLaws tri hi hs hp hh

/-- Existence given the gluing and symmetry identities. The only
numerical input is the partition function ζ on closed manifolds. -/
theorem existence : Nonempty (QFTWithSpinStatistics.{max v₀ r₀} boundaryOps partitionFunction) := by
  let W := sectorRepresentatives partitionFunction symmetricLaws.toGluingIdentities.presentation.traceFolds
    cylinders
  obtain ⟨T,hT⟩ := symmetricLaws.coherentTensorators_nonempty W unitorLaws twistLaws tri hi hs
    (symmetricLaws.assocPentagon_of_pentagon hp) (symmetricLaws.swapHexagon_of_hexagon hh)
  exact ⟨symmetricLaws.fiberTheory W unitorLaws twistLaws T hT⟩

/-- Existence for the corresponding analytic presentation. -/
theorem analytic_existence :
    AnalyticData.Existence.{max v₀ r₀} symmetricLaws.toGluingIdentities.presentation partitionFunction := by
  obtain ⟨M⟩ := symmetricLaws.existence partitionFunction unitorLaws twistLaws tri hi hs hp hh
  exact ⟨M.realization symmetricLaws.toGluingIdentities.isomorphismsOnCylinders⟩

/-- All three conclusions for the boundary system. The quantifiers over
theories in the comparison and symmetry statements are independent of the
universe chosen in the construction. -/
theorem reconstruction :
    Nonempty (QFTWithSpinStatistics.{max v₀ r₀} boundaryOps partitionFunction) ∧
    (∀ (𝒵₁ : QFTWithSpinStatistics.{h} boundaryOps partitionFunction)
      (𝒵₂ : QFTWithSpinStatistics.{h'} boundaryOps partitionFunction), Nonempty (𝒵₁.Iso 𝒵₂)) ∧
    (∀ 𝒵₁ : QFTWithSpinStatistics.{h} boundaryOps partitionFunction,
      CompactSpace 𝒵₁.Aut ∧ T2Space 𝒵₁.Aut ∧ IsTopologicalGroup 𝒵₁.Aut ∧
        ∀ B, (Submodule.span ℂ (Set.range (fun f : bordisms.Hom spatial.empty B =>
          𝒵₁.evolution.op f 𝒵₁.evolution.one))).topologicalClosure = fixedSubspace (𝒵₁.action B)) :=
  ⟨symmetricLaws.existence partitionFunction unitorLaws twistLaws tri hi hs hp hh,
    symmetricLaws.toGluingIdentities.uniqueness,
    symmetricLaws.toGluingIdentities.invariance⟩

end BoundaryOps.SymmetricLaws
end Wormholes.TracePairingData
