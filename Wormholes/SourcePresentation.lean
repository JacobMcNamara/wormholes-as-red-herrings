module

public import Wormholes.BoundaryFolding
public import Wormholes.BoundaryInvariance
public import Wormholes.PartialCompositionCoherence

/-!
# Gluing identities for Theorem 1.1

The identities used in the construction concern the ket bordism
of a composite or a disjoint union, the trace and the exchange
of two boundary components. They are proved for the bordisms of
§3 in `BordismIdentities`. Here we use them to construct the data
for the Hilbert–Schmidt category, prove uniqueness of the QFT
and identify the subspace spanned by prepared states.
-/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace Wormholes.TracePairingData
universe h h' i
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}


namespace BoundaryOps

/-- The identities for gluing, boundary isomorphisms and the trace. -/
structure GluingIdentities (boundaryOps : BoundaryOps kets) where
  glue : boundaryOps.Gluing
  ketBoundaryIsos : boundaryOps.KetBoundaryIsos
  coherent : ketBoundaryIsos.Coherent glue
  trace : boundaryOps.TraceSwap

namespace GluingIdentities

variable {boundaryOps : BoundaryOps kets} (L : boundaryOps.GluingIdentities)

/-- The data used to define composition, the tensor product and the
action of boundary isomorphisms on states, before specifying ζ. -/
def presentation : AnalyticData kets :=
  L.glue.analyticData (L.glue.traceFolds L.ketBoundaryIsos.tracePairing_post L.trace)
    L.ketBoundaryIsos.partialComposition L.coherent.gluing

theorem isomorphismsOnCylinders : boundaryOps.IsomorphismsOnCylinders L.presentation :=
  L.glue.isomorphismsOnCylinders _ _ _

variable (𝒵₁ : QFTWithSpinStatistics.{h} boundaryOps partitionFunction)
  (𝒵₂ : QFTWithSpinStatistics.{h'} boundaryOps partitionFunction)

include L

/-- Theorem 1.1(b) for bordisms satisfying these gluing identities. -/
theorem uniqueness : Nonempty (𝒵₁.Iso 𝒵₂) :=
  𝒵₁.uniqueness 𝒵₂ L.isomorphismsOnCylinders

/-- Theorem 1.1(c) for bordisms satisfying these gluing identities. -/
theorem invariance :
    CompactSpace 𝒵₁.Aut ∧ T2Space 𝒵₁.Aut ∧ IsTopologicalGroup 𝒵₁.Aut ∧
      ∀ B, (Submodule.span ℂ (Set.range (fun f : bordisms.Hom spatial.empty B =>
        𝒵₁.evolution.op f 𝒵₁.evolution.one))).topologicalClosure = fixedSubspace (𝒵₁.action B) :=
  𝒵₁.invariance L.isomorphismsOnCylinders

/-- Equivalent quantification over all boundary-theory automorphisms. -/
theorem prepared_iff_forall_iso (B : Obj) (x : 𝒵₁.evolution.stateSpace B) :
    x ∈ (Submodule.span ℂ (Set.range (fun f : bordisms.Hom spatial.empty B =>
      𝒵₁.evolution.op f 𝒵₁.evolution.one))).topologicalClosure ↔
      ∀ e : 𝒵₁.Iso 𝒵₁, e.val B x = x :=
  𝒵₁.prepared_iff_forall_iso L.isomorphismsOnCylinders B x

end GluingIdentities
end BoundaryOps
end Wormholes.TracePairingData
