module

public import Wormholes.BoundaryGluing

/-!
# Folding the trace twice (Proposition B.1, Figure 18)

For i : B ⟶ C and j : A ⟶ B, use the ket bordism of i ⊔ j†.
One also needs the preparation obtained by exchanging the two copies
of B. When written on the incoming boundary of i ⊔ j†, the exchange
uses the symmetry and one twist. Equation (3.28) then joins the
two traces into the trace of a composite. `Gluing.traceFolds` proves
the three identities of closed manifolds used in `trace_bound`.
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
variable (boundaryOps : BoundaryOps kets) {A B C : Obj}

/-- For u : A → B and N : A → C, changing the incoming identification
gives N ∘ u⁻¹ : B → C. Unitarity lets us write this as (u ∘ N†)†. -/
def pre (u : boundaryOps.Iso A B) (f : bordisms.Hom A C) : bordisms.Hom B C :=
  bordisms.dag (boundaryOps.post u (bordisms.dag f))

/-- The ordinary trace after the exchange with θ is the
ordinary trace of the composite. -/
def TraceSwap : Prop :=
  ∀ A (f g : bordisms.Hom A A),
    bordisms.bordismTrace (boundaryOps.pre (boundaryOps.twistedSwap A A) (disjointUnion.pair f g)) =
      bordisms.bordismTrace (bordisms.comp f g)

variable {boundaryOps} (gluing : boundaryOps.Gluing)
  (hu : ∀ {A B C} (u : boundaryOps.Iso B C) (f g : bordisms.Hom A B),
    bordisms.tracePairing (boundaryOps.post u f) (boundaryOps.post u g) = bordisms.tracePairing f g)
  (ht : boundaryOps.TraceSwap)

include gluing in
theorem Gluing.comp_pre {E : Obj} (u : boundaryOps.Iso A B) (f : bordisms.Hom C E) (g : bordisms.Hom A C) :
    bordisms.comp f (boundaryOps.pre u g) = boundaryOps.pre u (bordisms.comp f g) := by
  unfold pre
  rw [bordisms.reverse, ← gluing.post_comp, bordisms.reverse, bordisms.invol]

include hu in
theorem tracePairing_pre (u : boundaryOps.Iso A B) (f g : bordisms.Hom A C) :
    bordisms.tracePairing (boundaryOps.pre u f) (boundaryOps.pre u g) = bordisms.tracePairing f g := by
  unfold pre
  rw [bordisms.tracePairing_dag, hu, bordisms.tracePairing_star, bordisms.tracePairing_dag,
    bordisms.tracePairing_star]

omit [TopologicalSpace Closed] in
theorem tracePairing_pair_dagger (disjointUnion : bordisms.TensorData) (i k : bordisms.Hom B C)
    (j l : bordisms.Hom A B) :
    bordisms.tracePairing (disjointUnion.pair i (bordisms.dag j)) (disjointUnion.pair k (bordisms.dag l)) =
      bordisms.tracePairing i k * bordisms.tracePairing l j := by
  rw [disjointUnion.tracePairing_pair, bordisms.tracePairing_dag, bordisms.tracePairing_star]

include gluing ht in
theorem Gluing.tracePairing_twistedSwap (i k : bordisms.Hom B C) (j l : bordisms.Hom A B) :
    bordisms.tracePairing (disjointUnion.pair i (bordisms.dag j)) (boundaryOps.pre (boundaryOps.twistedSwap
      B B) (disjointUnion.pair k (bordisms.dag l))) =
      bordisms.tracePairing (bordisms.comp i l) (bordisms.comp k j) := by
  unfold TracePairingData.tracePairing
  rw [gluing.comp_pre, disjointUnion.dagger, bordisms.invol, ← disjointUnion.interchange, ht,
    bordisms.reverse, bordisms.assoc, bordisms.assoc, bordisms.cyclic _ (bordisms.dag l), bordisms.assoc,
      bordisms.assoc]

/-- The three closed-manifold identities needed for the trace estimate,
on all four-boundary systems. -/
def Gluing.traceFolds (gluing : boundaryOps.Gluing)
    (hu : ∀ {A B C} (u : boundaryOps.Iso B C) (f g : bordisms.Hom A B),
      bordisms.tracePairing (boundaryOps.post u f) (boundaryOps.post u g) = bordisms.tracePairing f g)
    (ht : boundaryOps.TraceSwap) : bordisms.TraceFolds := fun A B C =>
  { boundary := bordisms.ketBoundary (disjointUnion.obj B B) (disjointUnion.obj C A)
    straight := fun i j => bordisms.ketBordism _ _ (disjointUnion.pair i (bordisms.dag j))
    crossed := fun i j => bordisms.ketBordism _ _ (boundaryOps.pre (boundaryOps.twistedSwap B B)
      (disjointUnion.pair i (bordisms.dag j)))
    product := by
      intro i j k l
      rw [bordisms.pairing]
      exact tracePairing_pair_dagger disjointUnion i k j l
    permuted := by
      intro i j k l
      rw [bordisms.pairing]
      exact (tracePairing_pre hu _ _ _).trans (tracePairing_pair_dagger disjointUnion i k j l)
    crossing := by
      intro i j k l
      rw [bordisms.pairing]
      exact gluing.tracePairing_twistedSwap ht i k j l }

end BoundaryOps
end Wormholes.TracePairingData
