module

public import Wormholes.ProjectorPermutation
public import Wormholes.SourcePresentation
public import Wormholes.TensoratorSpace

/-!
# Integer dimensions before construction of a realization

The extra data below are identities of boundary identifications and
bordisms. In particular neither permutation Gram data nor a dimension
function nor a Hilbert-space realization are supplied.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds} {A B C : Obj}

namespace BoundaryOps
variable {boundaryOps : BoundaryOps kets} (ketIsos : boundaryOps.KetBoundaryIsos) (partitionFunction :
  PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)

/-- Permutations of repeated disjoint unions, with their geometric laws. -/
structure SymmetricLaws (boundaryOps : BoundaryOps kets) extends boundaryOps.GluingIdentities where
  posts : boundaryOps.PostLaws
  swaps : boundaryOps.SwapCoherence
  dualityAndSymmetry : ketBoundaryIsos.DualityAndSymmetry
  perms : ∀ A, boundaryOps.Permutations A

namespace SymmetricLaws
open scoped Classical

variable (symmetricLaws : boundaryOps.SymmetricLaws) {partitionFunction : PartitionFunction reflection}
  {traceFolds : bordisms.TraceFolds}
  (sectors : SectorRepresentatives bordisms partitionFunction traceFolds)

include symmetricLaws in
theorem permutationKets (p : ProjectorImage bordisms partitionFunction traceFolds) (hp : p.IsMinimal) :
    Nonempty (bordisms.PermutationKets partitionFunction (p.dimension cylinders hp)) := by
  obtain ⟨a, ha⟩ := minimal_is_hilbertSchmidt partitionFunction traceFolds cylinders hp
  rw [p.dimension_eq cylinders hp a ha]
  exact (symmetricLaws.perms p.obj).permutationKets partitionFunction traceFolds symmetricLaws.posts
    symmetricLaws.coherent symmetricLaws.trace symmetricLaws.swaps
    symmetricLaws.dualityAndSymmetry hp a ha

include symmetricLaws in
/-- The dimension d_μ of a simple object is a positive integer. -/
theorem dimension (p : ProjectorImage bordisms partitionFunction traceFolds) (hp : p.IsMinimal) :
    ∃ m : ℕ, 0 < m ∧ p.dimension cylinders hp = (m : ℝ) := by
  obtain ⟨V⟩ := symmetricLaws.permutationKets p hp
  obtain ⟨m, hm⟩ := V.integral
  have h := p.dimension_ge_one cylinders hp
  rw [hm] at h
  exact ⟨m, by exact_mod_cast (zero_lt_one.trans_le h), hm⟩

include symmetricLaws in
theorem integralSectorDimensions : sectors.IntegralSectorDimensions cylinders := by
  intro i
  obtain ⟨m, _, hm⟩ := symmetricLaws.dimension (sectors.rep i) (sectors.minimal i)
  exact ⟨m, hm⟩

theorem d_fusion (i j : sectors.Index)
    (resolution : sectors.Resolution (sectors.fusionObject cylinders
      symmetricLaws.ketBoundaryIsos.partialComposition symmetricLaws.coherent.gluing i j)) :
    sectors.d cylinders i * sectors.d cylinders j = ∑ p : resolution.pieces, sectors.d cylinders
      (resolution.label p) :=
  sectors.d_fusion cylinders _ _ (symmetricLaws.integralSectorDimensions sectors) i j resolution

/-- Individual unitary identifications, before imposing coherence equations. -/
def tensorators : sectors.Tensorators cylinders symmetricLaws.ketBoundaryIsos.partialComposition
    symmetricLaws.coherent.gluing :=
  sectors.initialTensorators cylinders _ _ (symmetricLaws.integralSectorDimensions sectors)

theorem finite_sectorPairs {I : Type*}
    (q : I → sectors.MatrixEquation cylinders symmetricLaws.ketBoundaryIsos.partialComposition
      symmetricLaws.coherent.gluing) :
    (∃ T, ∀ i, (q i).Holds T) ↔
      ∀ s : Finset I, ∃ T, (∀ i ∈ s, (q i).Holds T) ∧
        ∀ b ∉ s.biUnion (fun i => (q i).sectorPairs), T b = symmetricLaws.tensorators sectors b :=
  sectors.tensorators_iff_finite_sectorPairs (symmetricLaws.integralSectorDimensions sectors) q

end SymmetricLaws
end BoundaryOps
end Wormholes.TracePairingData
