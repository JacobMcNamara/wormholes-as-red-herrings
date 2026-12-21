module

public import Wormholes.LiftAlgebra

/-!
# Uniform bounds for the approximation by cylinders

For 0 < t ≤ 1 the left action of C_B(t) on 𝒞_BU^HS(X → B)
has an operator norm bound independent of t and X. Bound the
Hilbert–Schmidt norm on [1,2], then use self-adjointness and
the semigroup law (3.22) to halve the parameter repeatedly.
The bound gives a simultaneous estimate for approximations
to morphisms of 𝒞_BU^vN by Hilbert–Schmidt morphisms.
-/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace Wormholes

/-- A dyadic squaring law transports a fixed bound on `[1,2]` to an
explicit bound on `(0,1]`. The explicit bound lets a single constant serve
an arbitrary family of such scalar functions. -/
theorem bound_near_zero_of_square_doubling (a : ℝ → ℝ) (M : ℝ)
    (hsquare : ∀ t, 0 < t → a (2 * t) = a t ^ 2)
    (hband : ∀ t ∈ Icc (1 : ℝ) 2, a t ≤ M) :
    ∀ t, 0 < t → t ≤ 1 → a t ≤ max 1 M := by
  have hstep (t : ℝ) (ht : 0 < t) : a t ≤ max 1 (a (2 * t)) := by
    by_cases hsmall : a t ≤ 1
    · exact hsmall.trans (le_max_left _ _)
    · have hlarge : 1 < a t := lt_of_not_ge hsmall
      have hle : a t ≤ a (2 * t) := by rw [hsquare t ht]; nlinarith
      exact hle.trans (le_max_right _ _)
  have hdyadic (t : ℝ) (ht : 0 < t) (n : ℕ) :
      a t ≤ max 1 (a ((2 : ℝ) ^ n * t)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      apply ih.trans
      apply max_le (le_max_left _ _)
      rw [pow_succ', mul_assoc]
      exact hstep ((2 : ℝ) ^ n * t) (by positivity)
  intro t ht ht1
  have hinv : (1 : ℝ) ≤ 1 / t := (le_div_iff₀ ht).mpr (by simpa using ht1)
  obtain ⟨n, hnle, hnlt⟩ := exists_nat_pow_near hinv (by norm_num : (1 : ℝ) < 2)
  have hlow : 1 < (2 : ℝ) ^ (n + 1) * t := (div_lt_iff₀ ht).mp hnlt
  have hupper : (2 : ℝ) ^ (n + 1) * t ≤ 2 := by
    have hbase : (2 : ℝ) ^ n * t ≤ 1 := (le_div_iff₀ ht).mp hnle
    rw [pow_succ]
    nlinarith
  exact (hdyadic t ht (n + 1)).trans
    (max_le_max_left 1 (hband _ ⟨hlow.le, hupper⟩))

namespace TracePairingData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {B C : Obj}
  (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds) (cylinders :
    bordisms.CylinderSemigroup)

/-- Positive cylinders have one uniform near-zero norm bound simultaneously
in every incoming-boundary Hilbert space. -/
theorem left_cylinder_uniform_bound (B : Obj) :
    ∃ M : ℝ, 1 ≤ M ∧
      ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ X : Obj, ‖left partitionFunction traceFolds X (cylinders.cyl B t)‖ ≤ M := by
  have hcont : ContinuousOn (fun t => ‖bordisms.ket partitionFunction (cylinders.cyl B t)‖) (Icc (1 : ℝ) 2) :=
    ((continuous_cylinder_ket partitionFunction cylinders B).mono
      (by intro t ht; exact lt_of_lt_of_le zero_lt_one ht.1)).norm
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hcont
  refine ⟨max 1 M, le_max_left _ _, ?_⟩
  intro t ht ht1 X
  apply bound_near_zero_of_square_doubling
    (fun s => ‖left partitionFunction traceFolds X (cylinders.cyl B s)‖) M ?_ ?_ t ht ht1
  · intro s hs
    have hself : IsSelfAdjoint (left partitionFunction traceFolds X (cylinders.cyl B s)) := by
      change (left partitionFunction traceFolds X (cylinders.cyl B s)).adjoint =
        left partitionFunction traceFolds X (cylinders.cyl B s)
      rw [left_adjoint, cylinders.self B s hs]
    rw [two_mul, cylinders.add B s s hs hs, left_comp]
    exact hself.norm_mul_self
  · intro s hs
    exact (left_norm_le partitionFunction traceFolds X (bordisms.ket partitionFunction (cylinders.cyl B
      s))).trans
      (hM (mem_image_of_mem _ hs))

/-- For T ∶ B → C, the regular action of T_B |C_B(t)⟩ is bounded
uniformly over 0 < t ≤ 1 and all incoming spatial manifolds X. -/
theorem regularL_collar_uniform_bound {leftFamily : bordisms.LeftFamily partitionFunction B C}
    (hT : InBicommutant partitionFunction traceFolds leftFamily) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ X : Obj,
      ‖regularL partitionFunction traceFolds (leftFamily B (bordisms.ket partitionFunction (cylinders.cyl B
        t))) X‖ ≤ M := by
  obtain ⟨L, hL, hleft⟩ := left_cylinder_uniform_bound partitionFunction traceFolds cylinders B
  obtain ⟨N, hN⟩ := hT.1
  have hNnonneg : 0 ≤ N := (norm_nonneg (leftFamily B)).trans (hN B)
  refine ⟨N * L, mul_nonneg hNnonneg (by linarith), ?_⟩
  intro t ht ht1 X
  change ‖compose partitionFunction traceFolds X B C (leftFamily B (bordisms.ket partitionFunction
    (cylinders.cyl B t)))‖ ≤ N * L
  rw [multiplier_regularL partitionFunction traceFolds hT]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (hN X) (hleft t ht ht1 X) (norm_nonneg _) hNnonneg)

/-- The same bound holds as t ↓ 0, simultaneously for all X. -/
theorem regularL_collar_eventually_uniform_bound {leftFamily : bordisms.LeftFamily partitionFunction B C}
    (hT : InBicommutant partitionFunction traceFolds leftFamily) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ X : Obj,
      ‖regularL partitionFunction traceFolds (leftFamily B (bordisms.ket partitionFunction (cylinders.cyl B
        t))) X‖ ≤ M := by
  obtain ⟨M, hM, hbound⟩ := regularL_collar_uniform_bound partitionFunction traceFolds cylinders hT
  refine ⟨M, hM, ?_⟩
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hpos, hsmall] with t ht hlt
  exact hbound t ht hlt.le

namespace EuclideanEvolution

variable {spatial : bordisms.SpatialData} {evolution : EuclideanEvolution spatial partitionFunction cylinders}
  (K : ∀ A B, evolution.HomKetData A B)

/-- The lifts of the regular collar approximants converge strongly to the
lift of the original multiplier. -/
theorem tendsto_lift_regular {leftFamily : bordisms.LeftFamily partitionFunction B C}
    (hT : InBicommutant partitionFunction traceFolds leftFamily) (x : evolution.stateSpace B) :
    Tendsto (fun t => lift K
      (regularL_inBicommutant partitionFunction traceFolds (leftFamily B (bordisms.ket partitionFunction
        (cylinders.cyl B t)))) x)
      (𝓝[>] 0) (𝓝 (lift K hT x)) := by
  simpa only [lift_regular] using tendsto_lift K hT x

end EuclideanEvolution
end TracePairingData
end Wormholes
