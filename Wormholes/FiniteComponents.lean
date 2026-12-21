module

public import Wormholes.HilbertSchmidtProjectors
public import Wormholes.FiniteDecomposition
public import Wormholes.LiftAlgebra

/-!
# Decomposing a vector fixed by a Hilbert–Schmidt projector

Write the projector as a finite sum of mutually orthogonal minimal
projectors. By linearity its action on ℋ̃_A is the sum of their actions.
Applying this equality to x gives the desired decomposition.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.Realization

universe h

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
  {identities : AnalyticData kets} (𝒵 : Realization.{h} identities partitionFunction)

/-- A vector fixed by a Hilbert–Schmidt projector is a finite sum
of vectors fixed by minimal projectors. The ambient ℋ̃_A may be infinite-dimensional. -/
theorem finite_components (A : Obj) (x : 𝒵.evolution.stateSpace A) (hx : 𝒵.FixedByHSProjector A x) :
    ∃ n : ℕ, ∃ v : Fin n → 𝒵.evolution.stateSpace A,
      (∀ i, 𝒵.FixedByMinimalProjector A (v i)) ∧ ∑ i, v i = x := by
  classical
  obtain ⟨p, hp, ⟨a, ha⟩, hfix⟩ := hx
  obtain ⟨s, hs, _, hsum⟩ := finite_decomposition_of_regular partitionFunction identities.traceFolds hp ha
  let f : s → vNHom partitionFunction identities.traceFolds A A :=
    fun leftFamily => ⟨leftFamily.val, (hs leftFamily.val leftFamily.property).1.1.mem⟩
  have hsumf : (∑ leftFamily : s, f leftFamily) = ⟨p, hp.mem⟩ := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    change (∑ leftFamily : s, leftFamily.val) = p
    exact (Finset.sum_coe_sort s (fun leftFamily : bordisms.LeftFamily partitionFunction A A =>
      leftFamily)).trans hsum
  let w : s → 𝒵.evolution.stateSpace A := fun leftFamily => 𝒵.extended (hs leftFamily.val
    leftFamily.property).1.1.mem x
  have hw (leftFamily : s) : 𝒵.FixedByMinimalProjector A (w leftFamily) := by
    refine ⟨leftFamily.val, (hs leftFamily.val leftFamily.property).1, ?_⟩
    exact EuclideanEvolution.lift_projector_fixed 𝒵.presentation (hs leftFamily.val leftFamily.property).1.1 x
  have hw_sum : ∑ leftFamily : s, w leftFamily = x := by
    have he := congrArg (EuclideanEvolution.liftLinear 𝒵.presentation identities.traceFolds A A) hsumf
    rw [map_sum] at he
    have hv := congrArg (fun T => T x) he
    change (∑ leftFamily : s, 𝒵.extended (hs leftFamily.val leftFamily.property).1.1.mem) x =
      𝒵.extended hp.mem x at hv
    simpa only [sum_apply, hfix] using hv
  let e := (Fintype.equivFin s).symm
  refine ⟨Fintype.card s, fun i => w (e i), fun i => hw (e i), ?_⟩
  exact (e.sum_comp w).trans hw_sum

end Wormholes.TracePairingData.Realization
