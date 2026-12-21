module

public import Wormholes.ProjectorSum
public import Wormholes.LiftContinuity
public import Wormholes.LiftAlgebra

/-!
# Strong orthogonal sums under the multiplier lift

Finite orthogonal sums are uniformly contractive. Consequently the strong
continuity of the multiplier lift carries their sum to the lift of the join.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {A : Obj}
  (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)

/-- The sum of finitely many pairwise orthogonal projectors acts
on 𝒞_BU^HS(X → A) with norm at most one, for every X. -/
theorem norm_sum_projections_le_one (s : Set (bordisms.LeftFamily partitionFunction A A))
    (hs : ∀ p ∈ s, IsProjector partitionFunction traceFolds p) (horth : s.Pairwise Orthogonal)
    (t : Finset s) (X : Obj) : ‖∑ q ∈ t, q.val X‖ ≤ 1 := by
  have hp (q : s) : IsStarProjection (q.val X) := by
    constructor
    · exact ContinuousLinearMap.ext ((hs q.val q.property).idem X)
    · exact (hs q.val q.property).self X
  apply IsStarProjection.norm_le
  apply IsStarProjection.sum (fun q _ => hp q)
  intro p _ q _ hpq
  apply ((hp p).isSelfAdjoint.isStarOrtho_iff_mul_eq_zero
    (hp q).isSelfAdjoint).mpr
  exact ContinuousLinearMap.ext
    (horth p.property q.property (fun h => hpq (Subtype.ext h)) X)

namespace EuclideanEvolution

variable {spatial : bordisms.SpatialData} {partitionFunction : PartitionFunction reflection} {cylinders :
  bordisms.CylinderSemigroup}
  {evolution : EuclideanEvolution spatial partitionFunction cylinders}

/-- The multiplier lift preserves arbitrary strong sums of pairwise
orthogonal projections. -/
theorem hasSum_lift_projectorJoin (traceFolds : bordisms.TraceFolds) (K : ∀ A B, evolution.HomKetData A B)
    (s : Set (bordisms.LeftFamily partitionFunction A A)) (hs : ∀ p ∈ s, IsProjector partitionFunction
      traceFolds p)
    (horth : s.Pairwise Orthogonal) (x : evolution.stateSpace A) :
    HasSum (fun q : s => lift K (hs q.val q.property).mem x)
      (lift K (projectorJoin_isProjector partitionFunction traceFolds s hs).mem x) := by
  classical
  let f : s → vNHom partitionFunction traceFolds A A := fun q => ⟨q.val, (hs q.val q.property).mem⟩
  let T : Finset s → bordisms.LeftFamily partitionFunction A A := fun t => (∑ q ∈ t, f q).val
  have hT (t : Finset s) : InBicommutant partitionFunction traceFolds (T t) := (∑ q ∈ t, f q).property
  have hstrong (y : bordisms.HSHom partitionFunction A A) :
      Filter.Tendsto (fun t => T t A y) Filter.atTop
        (nhds (projectorJoin partitionFunction s A y)) := by
    have hy := hasSum_projectorJoin partitionFunction traceFolds s hs horth A y
    change Filter.Tendsto (fun t : Finset s => ∑ q ∈ t, q.val A y) Filter.atTop
      (nhds (projectorJoin partitionFunction s A y)) at hy
    simpa only [T, f, Submodule.coe_sum, Finset.sum_apply, sum_apply] using hy
  have hbound : ∃ M : ℝ, ∀ᶠ t in Filter.atTop, ‖T t A‖ ≤ M := by
    refine ⟨1, Filter.Eventually.of_forall fun t => ?_⟩
    simpa only [T, f, Submodule.coe_sum, Finset.sum_apply] using
      norm_sum_projections_le_one partitionFunction traceFolds s hs horth t A
  have hsum (t : Finset s) :
      lift K (hT t) = ∑ q ∈ t, lift K (hs q.val q.property).mem := by
    change liftLinear K traceFolds A A (∑ q ∈ t, f q) = _
    rw [map_sum]
    rfl
  have hlim := tendsto_lift_of_source_strong_bound K hT
    (projectorJoin_isProjector partitionFunction traceFolds s hs).mem hstrong hbound x
  change Filter.Tendsto
    (fun t : Finset s => ∑ q ∈ t, lift K (hs q.val q.property).mem x)
    Filter.atTop (nhds (lift K (projectorJoin_isProjector partitionFunction traceFolds s hs).mem x))
  simpa only [hsum, sum_apply] using hlim

end EuclideanEvolution
end Wormholes.TracePairingData
