module
public import Wormholes.MultiplierEstimate
public import Wormholes.LimitOperator

/-!
# Extending the action on QFT states to 𝒞_BU^vN

Let T ∶ B → C be represented by the operators T_A of (7.23).
Applying T_B to |C_B(t)⟩ gives a Hilbert–Schmidt morphism B → C.
Its action on ℋ̃_B has a strong limit as t ↓ 0. The resulting
operator T̂ satisfies T̂ f̂ x = (T_A f)̂ x for f ∈ 𝒞_BU^HS(A → B)
and x ∈ ℋ̃_A. We use (4.8) to prove uniqueness.
-/
@[expose] public noncomputable section
open Filter
open scoped Topology
namespace Wormholes.TracePairingData.EuclideanEvolution
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {partitionFunction : PartitionFunction reflection} {cylinders :
    bordisms.CylinderSemigroup}
  {evolution : EuclideanEvolution spatial partitionFunction cylinders} {A B C E : Obj}
  (traceFolds : bordisms.TraceFolds) (K : ∀ A B, evolution.HomKetData A B)

variable {traceFolds} {leftFamily : bordisms.LeftFamily partitionFunction B C}

theorem exists_lift (hT : InBicommutant partitionFunction traceFolds leftFamily) :
    ∃ U : evolution.stateSpace B →L[ℂ] evolution.stateSpace C, ‖U‖ ≤ ‖leftFamily B‖ ∧ ∀ x,
      Tendsto (fun t => (K B C).action (leftFamily B (bordisms.ket partitionFunction (cylinders.cyl B t))) x)
        (𝓝[>] 0) (𝓝 (U x)) := by
  apply exists_strongLimit_of_dominated _ (fun t => evolution.op (cylinders.cyl B t))
    (fun t => (K B C).action (leftFamily B (bordisms.ket partitionFunction (cylinders.cyl B t)))) _
      (norm_nonneg _) (evolution.nondegenerate B)
  · intro i x
    simpa only [HomKetData.action_ket] using
      action_multiplier_le traceFolds K hT (bordisms.ket partitionFunction (cylinders.cyl B i)) x
  · intro i j x
    simpa only [map_sub, sub_apply, HomKetData.action_ket] using
      action_multiplier_le traceFolds K hT (bordisms.ket partitionFunction (cylinders.cyl B i) - bordisms.ket
        partitionFunction (cylinders.cyl B j)) x

/-- The operator T̂ ∶ ℋ̃_B → ℋ̃_C extending the action of Hilbert–Schmidt morphisms. -/
def lift (hT : InBicommutant partitionFunction traceFolds leftFamily) : evolution.stateSpace B →L[ℂ]
    evolution.stateSpace C :=
  Classical.choose (exists_lift K hT)

theorem lift_norm_le (hT : InBicommutant partitionFunction traceFolds leftFamily) : ‖lift K hT‖ ≤
    ‖leftFamily B‖ :=
  (Classical.choose_spec (exists_lift K hT)).1

theorem tendsto_lift (hT : InBicommutant partitionFunction traceFolds leftFamily) (x : evolution.stateSpace B) :
    Tendsto (fun t => (K B C).action (leftFamily B (bordisms.ket partitionFunction (cylinders.cyl B t))) x)
      (𝓝[>] 0) (𝓝 (lift K hT x)) :=
  (Classical.choose_spec (exists_lift K hT)).2 x

theorem lift_action (hT : InBicommutant partitionFunction traceFolds leftFamily)
    (f : bordisms.HSHom partitionFunction A B) (x : evolution.stateSpace A) :
    lift K hT ((K A B).action f x) = (K A C).action (leftFamily A f) x := by
  apply tendsto_nhds_unique (tendsto_lift K hT ((K A B).action f x))
  have h : Continuous (fun g => (K A C).action g x) := by fun_prop
  apply (h.continuousAt.tendsto.comp (regularL_approx partitionFunction traceFolds cylinders
    (rightLinear_of_inBicommutant partitionFunction traceFolds hT) A f)).congr'
  apply Eventually.of_forall
  intro t
  change (K A C).action (compose partitionFunction traceFolds A B C (leftFamily B (bordisms.ket
    partitionFunction (cylinders.cyl B t))) f) x = _
  rw [action_compose traceFolds K, ContinuousLinearMap.comp_apply]

theorem lift_op (hT : InBicommutant partitionFunction traceFolds leftFamily) (f : bordisms.Hom A B)
    (x : evolution.stateSpace A) :
    lift K hT (evolution.op f x) = (K A C).action (leftFamily A (bordisms.ket partitionFunction f)) x := by
  simpa only [HomKetData.action_ket] using lift_action K hT (bordisms.ket partitionFunction f) x

/-- The realized geometric endomorphisms suffice to test equality. -/
theorem ext_on_op {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {U V : evolution.stateSpace B →L[ℂ] Y}
    (h : ∀ (f : bordisms.Hom B B) (x : evolution.stateSpace B), U (evolution.op f x) = V (evolution.op f x)) :
    U = V := by
  ext x
  apply tendsto_nhds_unique (U.continuous.continuousAt.tendsto.comp (evolution.nondegenerate B x))
  apply (V.continuous.continuousAt.tendsto.comp (evolution.nondegenerate B x)).congr'
  exact Eventually.of_forall fun t => (h (cylinders.cyl B t) x).symm

theorem lift_unique (hT : InBicommutant partitionFunction traceFolds leftFamily)
    (U : evolution.stateSpace B →L[ℂ] evolution.stateSpace C)
    (h : ∀ (f : bordisms.Hom B B) (x : evolution.stateSpace B),
      U (evolution.op f x) = (K B C).action (leftFamily B (bordisms.ket partitionFunction f)) x) :
    U = lift K hT :=
  ext_on_op fun f x => (h f x).trans (lift_op K hT f x).symm

end Wormholes.TracePairingData.EuclideanEvolution
