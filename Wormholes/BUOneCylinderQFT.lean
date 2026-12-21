module

public import Wormholes.BUOneCylinder
public import Wormholes.ActionFaithful
public import Wormholes.BoundaryGeometry
public import Wormholes.QFTComparison

/-!
# One cylinder detects equality of the QFT operators of u and v

For unitary isomorphisms u, v ∶ A → B, the operators agree on
ℋ̃_A if and only if the kets of u ∘ C_A(t) and v ∘ C_A(t) agree
in 𝒞_BU^HS(A → B) for one t > 0. We use the injective map from
kets to operators, then take the strong limit in (4.8).
-/

@[expose] public section

open Filter
open scoped Topology

namespace Wormholes.TracePairingData.FunctorialQFT

universe h

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {boundaryOps : BoundaryOps kets}
  (𝒵 : FunctorialQFT.{h} boundaryOps partitionFunction) (symmetricLaws : boundaryOps.SymmetricLaws)
    (boundaryGeometry : boundaryOps.BoundaryGeometry)
  {A B : Obj}

include symmetricLaws boundaryGeometry

theorem op_eq_iff_ket_eq (f g : bordisms.Hom A B) :
    𝒵.evolution.op f = 𝒵.evolution.op g ↔ bordisms.ket partitionFunction f = bordisms.ket partitionFunction
      g := by
  let L := symmetricLaws.toGluingIdentities.isomorphismsOnCylinders
  let K : 𝒵.evolution.HomKetData A B :=
    ((𝒵.toQFTWithBilinearTensorMap.toQFTWithSpinStatistics L boundaryGeometry.twistLaws).realization
      L).presentation A B
  rw [← K.action_ket, ← K.action_ket, K.action_injective.eq_iff]

variable (traceFolds : bordisms.TraceFolds)

include traceFolds

/-- Detect equality of the two operators by changing the outgoing boundary identification of a single cylinder. -/
theorem map_eq_one_cylinder_iff (u v : boundaryOps.Iso A B) (t : ℝ) (ht : 0 < t) :
    (∀ x : 𝒵.evolution.stateSpace A, 𝒵.map u x = 𝒵.map v x) ↔
    bordisms.ket partitionFunction (boundaryOps.post u (cylinders.cyl A t)) = bordisms.ket partitionFunction
      (boundaryOps.post v (cylinders.cyl A t)) := by
  constructor
  · intro hm
    apply (𝒵.op_eq_iff_ket_eq symmetricLaws boundaryGeometry _ _).mp
    apply ContinuousLinearMap.ext
    intro x
    rw [𝒵.post, 𝒵.post, hm]
  · intro hk x
    have he := (CBU.post_eq_one_cylinder_iff symmetricLaws partitionFunction traceFolds u v t ht).mp hk
    refine tendsto_nhds_unique_of_eventuallyEq
      ((𝒵.map u).continuous.continuousAt.tendsto.comp (𝒵.evolution.nondegenerate A x))
      ((𝒵.map v).continuous.continuousAt.tendsto.comp (𝒵.evolution.nondegenerate A x)) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    change 𝒵.map u (𝒵.evolution.op (cylinders.cyl A s) x) = 𝒵.map v (𝒵.evolution.op (cylinders.cyl A s) x)
    rw [← 𝒵.post, ← 𝒵.post, (𝒵.op_eq_iff_ket_eq symmetricLaws boundaryGeometry _ _).mpr (he s hs)]

theorem map_one_cylinder_iff (u : boundaryOps.Iso A A) (t : ℝ) (ht : 0 < t) :
    (∀ x : 𝒵.evolution.stateSpace A, 𝒵.map u x = x) ↔
    bordisms.ket partitionFunction (boundaryOps.post u (cylinders.cyl A t)) = bordisms.ket partitionFunction
      (cylinders.cyl A t) := by
  simpa only [𝒵.ident, symmetricLaws.posts.ident] using 𝒵.map_eq_one_cylinder_iff symmetricLaws
    boundaryGeometry traceFolds u (boundaryOps.ident A) t ht

end Wormholes.TracePairingData.FunctorialQFT
