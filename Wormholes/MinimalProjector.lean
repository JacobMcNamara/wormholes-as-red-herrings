module
public import Wormholes.DyadicPowers
public import Wormholes.DyadicLimit
public import Wormholes.PositiveCorner
public import Wormholes.ProjectorTraceInequality

/-!
# Finding a finite projection under an arbitrary nonzero projection

Repeated squaring extracts a nonzero Hilbert idempotent at the extremal
spectrum of a normalized self-adjoint vector. This proves the subprojection
existence step of atomicity directly in the regular representation.
-/
open Filter
open scoped Topology
@[expose] public noncomputable section
namespace Wormholes.TracePairingData
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {A B C X : Obj}
  (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)


theorem regularL_isProjector {b : bordisms.HSHom partitionFunction A A}
    (hb : bordisms.dagger partitionFunction b = b)
    (hi : compose partitionFunction traceFolds A A A b b = b) :
    IsProjector partitionFunction traceFolds (regularL partitionFunction traceFolds b) := by
  refine ⟨regularL_inBicommutant partitionFunction traceFolds b, ?_, ?_⟩
  · intro X x
    unfold regularL
    rw [← compose_assoc, hi]
  · intro X
    unfold regularL
    rw [compose_adjoint, hb]

theorem extremal_projector {leftFamily : bordisms.LeftFamily partitionFunction A A}
    (hp : InBicommutant partitionFunction traceFolds leftFamily)
    (a : bordisms.HSHom partitionFunction A A) (ha : bordisms.dagger partitionFunction a = a)
      (hf : leftFamily A a = a)
    (hn : ‖compose partitionFunction traceFolds A A A a‖ = 1) :
    ∃ b : bordisms.HSHom partitionFunction A A, IsProjector partitionFunction traceFolds
      (regularL partitionFunction traceFolds b) ∧
      regularL partitionFunction traceFolds b ≠ 0 ∧ Under (regularL partitionFunction traceFolds b) leftFamily ∧
      compose partitionFunction traceFolds A A A a (compose partitionFunction traceFolds A A A a b) = b := by
  have hself : IsSelfAdjoint (compose partitionFunction traceFolds A A A a) := by
    change (compose partitionFunction traceFolds A A A a).adjoint = _
    rw [compose_adjoint, ha]
  obtain ⟨b, hlim, heigen⟩ :=
    tendsto_dyadic_iterates_fixed (compose partitionFunction traceFolds A A A a) hself hn.le a
  have hb : Tendsto (squareIterate partitionFunction traceFolds a) atTop (𝓝 b) := by
    simpa only [← squareIterate_eq partitionFunction traceFolds a] using hlim
  have hd : bordisms.dagger partitionFunction b = b := by
    apply tendsto_nhds_unique ((bordisms.dagger partitionFunction).continuous.continuousAt.tendsto.comp hb)
    exact hb.congr' (Eventually.of_forall fun n => (squareIterate_self partitionFunction traceFolds ha n).symm)
  have hi : compose partitionFunction traceFolds A A A b b = b := by
    have hc : Continuous (fun v : bordisms.HSHom partitionFunction A A => compose partitionFunction traceFolds
      A A A v v) := by fun_prop
    apply tendsto_nhds_unique (hc.continuousAt.tendsto.comp hb)
    exact hb.comp (tendsto_add_atTop_nat 1)
  have hf' : leftFamily A b = b := by
    apply tendsto_nhds_unique ((leftFamily A).continuous.continuousAt.tendsto.comp hb)
    exact hb.congr' (Eventually.of_forall fun n => (squareIterate_fixed partitionFunction traceFolds hp hf
      n).symm)
  refine ⟨b, regularL_isProjector partitionFunction traceFolds hd hi, ?_, ?_, heigen⟩
  · have hl := ((compose partitionFunction traceFolds A A A).continuous.continuousAt.tendsto.comp hb).norm
    have he : ‖regularL partitionFunction traceFolds b A‖ = 1 :=
      tendsto_nhds_unique hl (tendsto_const_nhds.congr'
        (Eventually.of_forall fun n => (squareIterate_one partitionFunction traceFolds ha hn n).symm))
    intro hzero
    rw [hzero, Pi.zero_apply, norm_zero] at he
    exact zero_ne_one he
  · intro X x
    unfold regularL
    rw [multiplier_compose partitionFunction traceFolds hp, hf']

variable (cylinders : bordisms.CylinderSemigroup)

include cylinders in
/-- In each nonzero projector P ∈ 𝒜_A there is a nonzero
Hilbert–Schmidt projector Q ≤ P. -/
theorem exists_hsProjector_le {leftFamily : bordisms.LeftFamily partitionFunction A A}
    (hp : IsProjector partitionFunction traceFolds leftFamily) (hn : leftFamily ≠ 0) :
    ∃ b : bordisms.HSHom partitionFunction A A, IsProjector partitionFunction traceFolds
      (regularL partitionFunction traceFolds b) ∧
      regularL partitionFunction traceFolds b ≠ 0 ∧ Under (regularL partitionFunction traceFolds b)
        leftFamily := by
  obtain ⟨a, _, hself, hf, hnorm⟩ :=
    exists_normalized_selfadjoint_in_corner partitionFunction traceFolds cylinders hp.mem hp.idem hn
  obtain ⟨b, hb, hne, hu, _⟩ := extremal_projector partitionFunction traceFolds hp.mem a hself hf hnorm
  exact ⟨b, hb, hne, hu⟩

include cylinders in
theorem exists_minimalProjector_le {leftFamily : bordisms.LeftFamily partitionFunction A A}
    (hp : IsProjector partitionFunction traceFolds leftFamily) (hn : leftFamily ≠ 0) :
    ∃ q, MinimalProjector partitionFunction traceFolds q ∧ Under q leftFamily := by
  obtain ⟨b, hb, hne, hu⟩ := exists_hsProjector_le partitionFunction traceFolds cylinders hp hn
  obtain ⟨q, hq, hle⟩ := exists_minimalProjector_le_of_hs partitionFunction traceFolds hb hne rfl
  exact ⟨q, hq, hle.trans hu⟩

include cylinders in
/-- Every minimal projector is Hilbert–Schmidt. -/
theorem minimal_is_hilbertSchmidt {leftFamily : bordisms.LeftFamily partitionFunction A A}
    (hp : MinimalProjector partitionFunction traceFolds leftFamily) :
    ∃ a : bordisms.HSHom partitionFunction A A, regularL partitionFunction traceFolds a = leftFamily := by
  obtain ⟨a, h, hn, hu⟩ := exists_hsProjector_le partitionFunction traceFolds cylinders hp.1 hp.2.1
  exact ⟨a, hp.2.2 _ h hu hn⟩

end Wormholes.TracePairingData
