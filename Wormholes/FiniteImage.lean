module

public import Wormholes.ProjectionRange
public import Wormholes.LiftAlgebra
public import Wormholes.MinimalProjector
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

/-!
# Finite-dimensional images of projections

The ket identities imply that a morphism in the Hilbert space completion
acts by a compact operator. When it acts by a projection, its restriction
to its image is the identity, so that image is finite dimensional.
This applies in particular to every minimal projection.
-/

@[expose] public noncomputable section

namespace Wormholes

/-- The fixed subspace of a compact operator is finite dimensional: its
compression to that subspace is the identity. No idempotence is needed here. -/
theorem finiteDimensional_projSpace_of_isCompactOperator
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (p : H →L[ℂ] H) (hp : IsCompactOperator p) : FiniteDimensional ℂ (projSpace p) := by
  have hc : IsCompactOperator (projRestrict p p p) :=
    (hp.comp_clm (projInclusion p)).clm_comp (projInclusion p).adjoint
  rw [projRestrict_self] at hc
  exact FiniteDimensional.of_isCompactOperator_id hc

namespace TracePairingData.EuclideanEvolution

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {partitionFunction : PartitionFunction reflection} {cylinders :
    bordisms.CylinderSemigroup}
  {evolution : EuclideanEvolution spatial partitionFunction cylinders} {traceFolds : bordisms.TraceFolds}
    {A : Obj}
  (K : ∀ A B, evolution.HomKetData A B)

/-- A regular multiplier lifts to the compact action of its representing
completed hom vector. -/
theorem lift_compact_of_hsProjector {leftFamily : bordisms.LeftFamily partitionFunction A A}
    (hp : InBicommutant partitionFunction traceFolds leftFamily) {a : bordisms.HSHom partitionFunction A A}
      (ha : regularL partitionFunction traceFolds a = leftFamily) :
    IsCompactOperator (lift K hp) := by
  subst leftFamily
  simpa only [lift_regular] using (K A A).action_compact a

/-- The realized image of a regularly represented projection is finite dimensional. -/
theorem finiteDimensional_image_of_hsProjector {leftFamily : bordisms.LeftFamily partitionFunction A A}
    (hp : IsProjector partitionFunction traceFolds leftFamily) {a : bordisms.HSHom partitionFunction A A}
      (ha : regularL partitionFunction traceFolds a = leftFamily) :
    FiniteDimensional ℂ (projSpace (lift K hp.mem)) :=
  finiteDimensional_projSpace_of_isCompactOperator _ (lift_compact_of_hsProjector K hp.mem ha)

/-- Every minimal regular double-commutant projection has a finite-dimensional
image under the action determined by the kets. -/
theorem finiteDimensional_projSpace_lift_of_minimal {leftFamily : bordisms.LeftFamily partitionFunction A A}
    (hp : MinimalProjector partitionFunction traceFolds leftFamily) :
    FiniteDimensional ℂ (projSpace (lift K hp.1.mem)) := by
  obtain ⟨a, ha⟩ := minimal_is_hilbertSchmidt partitionFunction traceFolds cylinders hp
  exact finiteDimensional_image_of_hsProjector K hp.1 ha

end TracePairingData.EuclideanEvolution
end Wormholes
