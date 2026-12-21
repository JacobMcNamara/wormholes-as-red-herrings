module

public import Wormholes.BoundaryUniqueness
public import Wormholes.InvariantStates

/-! # Invariance for theories with boundary identifications -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace Wormholes.TracePairingData
universe h h' i
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}


namespace QFTWithSpinStatistics

variable {boundaryOps : BoundaryOps kets} (𝒵₁ : QFTWithSpinStatistics.{h} boundaryOps partitionFunction)
  (𝒵₂ : QFTWithSpinStatistics.{h'} boundaryOps partitionFunction)
  {identities : AnalyticData kets} (hX : boundaryOps.IsomorphismsOnCylinders identities)


/-- Preparations use every arrow with empty incoming boundary. -/
theorem prepared_eq_span (B : Obj) : preparedSubspace (𝒵₁.evolution.prepare B) =
    (Submodule.span ℂ (Set.range (fun f : bordisms.Hom spatial.empty B =>
      𝒵₁.evolution.op f 𝒵₁.evolution.one))).topologicalClosure := by
  have h : Set.range (𝒵₁.evolution.prepare B) = Set.range (fun f : bordisms.Hom spatial.empty B =>
    𝒵₁.evolution.op f 𝒵₁.evolution.one) := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨(spatial.prepare B).symm a, rfl⟩
    · rintro ⟨f, rfl⟩
      exact ⟨spatial.prepare B f, by rw [EuclideanEvolution.prepare, Equiv.symm_apply_apply]⟩
  unfold preparedSubspace
  rw [h]

/-- The full symmetry group is compact Hausdorff, and the prepared
states span the invariant subspace after closure. Its action intertwines
the unitary isomorphisms of spatial manifolds by
`QFTWithSpinStatistics.compatible_iff`. -/
theorem invariance (hX : boundaryOps.IsomorphismsOnCylinders identities) :
    CompactSpace 𝒵₁.Aut ∧ T2Space 𝒵₁.Aut ∧ IsTopologicalGroup 𝒵₁.Aut ∧
      ∀ B, (Submodule.span ℂ (Set.range (fun f : bordisms.Hom spatial.empty B =>
        𝒵₁.evolution.op f 𝒵₁.evolution.one))).topologicalClosure = fixedSubspace (𝒵₁.action B) := by
  simp_rw [← 𝒵₁.prepared_eq_span]
  exact (𝒵₁.realization hX).invariantStates

/-- Pointwise formulation using every unitary family preserving the
identification at ∅, bordisms, boundary identifications, parity and disjoint unions. -/
theorem prepared_iff_forall_iso (hX : boundaryOps.IsomorphismsOnCylinders identities) (B : Obj)
    (x : 𝒵₁.evolution.stateSpace B) :
    x ∈ (Submodule.span ℂ (Set.range (fun f : bordisms.Hom spatial.empty B =>
      𝒵₁.evolution.op f 𝒵₁.evolution.one))).topologicalClosure ↔
    ∀ e : 𝒵₁.Iso 𝒵₁, e.val B x = x := by
  rw [(𝒵₁.invariance hX).2.2.2 B, mem_fixedSubspace_iff]
  exact ⟨fun h e => h (𝒵₁.autEquiv.symm e), fun h g => h (𝒵₁.autEquiv g)⟩

end QFTWithSpinStatistics
end Wormholes.TracePairingData
