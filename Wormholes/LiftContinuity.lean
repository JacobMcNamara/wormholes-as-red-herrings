module

public import Wormholes.StrongContinuity
public import Wormholes.MultiplierLift

/-!
# Strong continuity of the action on ℋ̃_B

For T ∶ B → C in 𝒞_BU^vN, the family (7.23) acts by left
multiplication on 𝒞_BU^HS(A → B) for each A. To prove strong
convergence of the induced operators ℋ̃_B → ℋ̃_C, it suffices
to have strong convergence and an eventual common norm bound
for the single choice A = B. Use Ĉ_B(t) → 1 strongly by (4.8).
-/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace Wormholes.TracePairingData.EuclideanEvolution

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {partitionFunction : PartitionFunction reflection} {cylinders :
    bordisms.CylinderSemigroup}
  {evolution : EuclideanEvolution spatial partitionFunction cylinders} {B C : Obj}
  {traceFolds : bordisms.TraceFolds} (K : ∀ A B, evolution.HomKetData A B)

/-- Only the operators 𝒞_BU^HS(B → B) → 𝒞_BU^HS(B → C) enter
the convergence and boundedness hypotheses. -/
theorem tendsto_lift_of_source_strong_bound
    {ι : Type*} {l : Filter ι}
    {T : ι → bordisms.LeftFamily partitionFunction B C} {leftFamily : bordisms.LeftFamily partitionFunction B C}
    (hT : ∀ i, InBicommutant partitionFunction traceFolds (T i)) (hT₀ : InBicommutant partitionFunction
      traceFolds leftFamily)
    (hstrong : ∀ f : bordisms.HSHom partitionFunction B B,
      Tendsto (fun i => T i B f) l (𝓝 (leftFamily B f)))
    (hbound : ∃ M : ℝ, ∀ᶠ i in l, ‖T i B‖ ≤ M) :
    ∀ x : evolution.stateSpace B, Tendsto (fun i => lift K (hT i) x) l (𝓝 (lift K hT₀ x)) := by
  obtain ⟨M, hM⟩ := hbound
  apply Wormholes.tendsto_strong_of_approximateIdentity_bound
    (fun i => lift K (hT i)) (lift K hT₀)
    (fun t => evolution.op (cylinders.cyl B t)) (evolution.nondegenerate B)
    ?_ (le_max_right M 0) ?_
  · intro t _ht x
    have hcontinuous : Continuous (fun f : bordisms.HSHom partitionFunction B C => (K B C).action f x) := by
      fun_prop
    have hlim := hcontinuous.continuousAt.tendsto.comp
      (hstrong (bordisms.ket partitionFunction (cylinders.cyl B t)))
    simpa only [lift_op, Function.comp_def] using hlim
  · filter_upwards [hM] with i hi
    exact (lift_norm_le K (hT i)).trans (hi.trans (le_max_left M 0))

/-- In particular, one may assume strong convergence for every A,
with an eventual common norm bound for A = B. -/
theorem tendsto_lift_of_strong_bound
    {ι : Type*} {l : Filter ι}
    {T : ι → bordisms.LeftFamily partitionFunction B C} {leftFamily : bordisms.LeftFamily partitionFunction B C}
    (hT : ∀ i, InBicommutant partitionFunction traceFolds (T i)) (hT₀ : InBicommutant partitionFunction
      traceFolds leftFamily)
    (hstrong : ∀ (A : Obj) (f : bordisms.HSHom partitionFunction A B),
      Tendsto (fun i => T i A f) l (𝓝 (leftFamily A f)))
    (hbound : ∃ M : ℝ, ∀ᶠ i in l, ‖T i B‖ ≤ M) :
    ∀ x : evolution.stateSpace B, Tendsto (fun i => lift K (hT i) x) l (𝓝 (lift K hT₀ x)) :=
  tendsto_lift_of_source_strong_bound K hT hT₀ (hstrong B) hbound

end Wormholes.TracePairingData.EuclideanEvolution
