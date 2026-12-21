module

public import Wormholes.BoundaryOps
public import Wormholes.UnitaryIntertwiners

/-!
# Naturality for unitary isomorphisms of spatial 𝓧-manifolds

Let u : A ⟶ B be a unitary isomorphism. A family of unitaries
intertwining the operators of all bordisms intertwines the maps
assigned to u. Indeed for each β > 0 it intertwines the operators
of u ∘ C_A(β). These operators converge strongly to û as β ↓ 0
by non-degeneracy (4.8). The same argument applies to fermion
parity and the symmetry group.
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
    {boundaryOps : BoundaryOps.{i} kets}

namespace QFTWithSpinStatistics

variable (𝒵₁ : QFTWithSpinStatistics.{h} boundaryOps partitionFunction)
  (𝒵₂ : QFTWithSpinStatistics.{h'} boundaryOps partitionFunction)

/-- The operators of u ∘ C_A(β) converge strongly to û as β ↓ 0. -/
theorem tendsto_post_cylinder {A B : Obj} (u : boundaryOps.Iso A B) (x : 𝒵₁.evolution.stateSpace A) :
    Tendsto (fun t => 𝒵₁.evolution.op (boundaryOps.post u (cylinders.cyl A t)) x)
      (𝓝[>] (0 : ℝ)) (𝓝 (𝒵₁.map u x)) := by
  simpa only [𝒵₁.post, Function.comp_def] using
    (𝒵₁.map u).continuous.continuousAt.tendsto.comp (𝒵₁.evolution.nondegenerate A x)

/-- Naturality on all bordisms implies naturality for u. -/
theorem comparison_map (e : 𝒵₁.evolution.UnitaryIntertwiner 𝒵₂.evolution) {A B : Obj}
    (u : boundaryOps.Iso A B) (x : 𝒵₁.evolution.stateSpace A) :
    e.app B (𝒵₁.map u x) = 𝒵₂.map u (e.app A x) := by
  apply tendsto_nhds_unique
    ((e.app B).continuous.continuousAt.tendsto.comp (𝒵₁.tendsto_post_cylinder u x))
  apply (𝒵₂.tendsto_post_cylinder u (e.app A x)).congr'
  exact Eventually.of_forall fun t => (e.natural A B (boundaryOps.post u (cylinders.cyl A t)) x).symm

/-- A unitary isomorphism u of spatial 𝓧-manifolds induces an even unitary. -/
theorem even_map {A B : Obj} (u : boundaryOps.Iso A B) (x : 𝒵₁.evolution.stateSpace A) :
    (𝒵₁.gradedTensor.grade B).parity (𝒵₁.map u x) = 𝒵₁.map u ((𝒵₁.gradedTensor.grade A).parity x) := by
  apply tendsto_nhds_unique
    ((𝒵₁.gradedTensor.grade B).parity.continuous.continuousAt.tendsto.comp
      (𝒵₁.tendsto_post_cylinder u x))
  apply (𝒵₁.tendsto_post_cylinder u ((𝒵₁.gradedTensor.grade A).parity x)).congr'
  exact Eventually.of_forall fun t => (𝒵₁.gradedTensor.even_op (boundaryOps.post u (cylinders.cyl A t)) x).symm

/-- The action of every symmetry commutes with û. -/
theorem symmetry_map (g : 𝒵₁.evolution.SymmetryGroup 𝒵₁.gradedTensor.constraints) {A B : Obj}
    (u : boundaryOps.Iso A B) (x : 𝒵₁.evolution.stateSpace A) :
    𝒵₁.evolution.symmetryAction 𝒵₁.gradedTensor.constraints B g (𝒵₁.map u x) =
      𝒵₁.map u (𝒵₁.evolution.symmetryAction 𝒵₁.gradedTensor.constraints A g x) := by
  apply tendsto_nhds_unique
    ((𝒵₁.evolution.symmetryAction 𝒵₁.gradedTensor.constraints B g).continuous.continuousAt.tendsto.comp
      (𝒵₁.tendsto_post_cylinder u x))
  apply (𝒵₁.tendsto_post_cylinder u (𝒵₁.evolution.symmetryAction 𝒵₁.gradedTensor.constraints A g x)).congr'
  exact Eventually.of_forall fun t =>
    (𝒵₁.evolution.symmetry_intertwines_op 𝒵₁.gradedTensor.constraints g (boundaryOps.post u (cylinders.cyl
      A t)) x).symm

end QFTWithSpinStatistics
end Wormholes.TracePairingData
