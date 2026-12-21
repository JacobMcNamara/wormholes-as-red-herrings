module

public import Wormholes.TwistedSymmetryAction

/-!
# The QFT identities on cylinders

Compose the unitary isomorphisms for disjoint union, the twist and
double conjugation with cylinders C_A(t), t > 0. The action of these
bordisms follows from the QFT identities and spin–statistics.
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


namespace QFTWithSpinStatistics

variable {boundaryOps : BoundaryOps kets} (𝒵₁ : QFTWithSpinStatistics.{h} boundaryOps partitionFunction)
  (𝒵₂ : QFTWithSpinStatistics.{h'} boundaryOps partitionFunction)
  {identities : AnalyticData kets} (hX : boundaryOps.IsomorphismsOnCylinders identities)


theorem homogeneous_evolution {A B : Obj} (f : bordisms.Hom A B) {p : Bool} {a : 𝒵₁.evolution.stateSpace A}
    (ha : (𝒵₁.gradedTensor.grade A).Homogeneous p a) :
    (𝒵₁.gradedTensor.grade B).Homogeneous p (𝒵₁.evolution.op f a) := by
  unfold Grading.Homogeneous at *
  rw [𝒵₁.gradedTensor.even_op, ha]
  cases p <;> simp

/-- For the bordisms specified by `IsomorphismsOnCylinders`, derive the
operator identities from the action of the unitary isomorphisms. -/
def realization (hX : boundaryOps.IsomorphismsOnCylinders identities) :
    Realization identities partitionFunction where
  evolution := 𝒵₁.evolution
  gradedTensor := 𝒵₁.gradedTensor
  unit := by
    constructor
    · intro A t ht x
      rw [hX.unitL A t ht, 𝒵₁.post, 𝒵₁.unitL]
    · intro A t ht x
      rw [hX.unitR A t ht, 𝒵₁.post, 𝒵₁.unitR]
  twist := by
    constructor
    · intro A t ht x p a b ha hb
      rw [hX.exchangeCylindersLeft A t ht]
      simp only [ContinuousLinearMap.flip_apply, 𝒵₁.post]
      rw [𝒵₁.gradedTensor.naturality, 𝒵₁.gradedTensor.naturality]
      exact 𝒵₁.map_exchangeOuterLeft (𝒵₁.homogeneous_evolution _ ha) (𝒵₁.homogeneous_evolution _ hb) _
    · intro A t ht x p a b ha hb
      rw [hX.exchangeCylindersRight A t ht, 𝒵₁.post, 𝒵₁.gradedTensor.naturality, 𝒵₁.gradedTensor.naturality]
      exact 𝒵₁.map_exchangeOuterRight (𝒵₁.homogeneous_evolution _ ha) (𝒵₁.homogeneous_evolution _ hb) _
  associativity := by
    intro A B C t ht x y z
    rw [hX.assoc A B C t ht, 𝒵₁.post, 𝒵₁.gradedTensor.naturality, 𝒵₁.gradedTensor.naturality, 𝒵₁.assoc]
  symmetry := by
    intro A B t ht p q a b ha hb
    rw [hX.swap A B t ht, 𝒵₁.post, 𝒵₁.gradedTensor.naturality]
    exact 𝒵₁.swap A B p q _ _ (𝒵₁.homogeneous_evolution _ ha) (𝒵₁.homogeneous_evolution _ hb)
  exchange := by
    intro A t ht p a b ha hb
    rw [hX.exchange A t ht, hX.double A t ht, 𝒵₁.post, 𝒵₁.post, 𝒵₁.gradedTensor.naturality,
      BoundaryOps.exchange, 𝒵₁.comp, 𝒵₁.map_twistedSwap (𝒵₁.homogeneous_evolution _ ha)
        (𝒵₁.homogeneous_evolution _ hb), 𝒵₁.pair, 𝒵₁.ident]

/-- The composite 𝒯̂_Ā 𝒯̂_A acts by the given identification A ≅ Ā̄. -/
theorem 𝒯_square (hX : boundaryOps.IsomorphismsOnCylinders identities) (A : Obj)
    (x : 𝒵₁.evolution.stateSpace A) :
    (𝒵₁.realization hX).𝒯 (kets.bar A) ((𝒵₁.realization hX).𝒯 A x) =
      𝒵₁.map (boundaryOps.double A) x := by
  let J := (𝒵₁.realization hX).𝒯
  have h₁ := (J (kets.bar A)).continuous.continuousAt.tendsto.comp
    ((J A).continuous.continuousAt.tendsto.comp (𝒵₁.evolution.nondegenerate A x))
  apply tendsto_nhds_unique h₁
  apply ((𝒵₁.map (boundaryOps.double A)).continuous.continuousAt.tendsto.comp (𝒵₁.evolution.nondegenerate A
    x)).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have he := (𝒵₁.realization hX).𝒯_square_cylinder A t ht x
  rw [hX.double A t ht] at he
  exact (𝒵₁.post _ _ x).symm.trans he

end QFTWithSpinStatistics
end Wormholes.TracePairingData
