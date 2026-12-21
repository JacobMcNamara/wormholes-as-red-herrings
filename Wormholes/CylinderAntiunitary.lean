module

public import Wormholes.ConjugateLimit
public import Wormholes.CylinderContraction

/-!
# Constructing 𝒯̂_A from the state |C_A(t)⟩

Write J_t : ℋ̃_A → ℋ̃_{Ā} for the antilinear contraction defined by
⟨y,J_t x⟩ = ⟨x ⊗ y | C_A(t)⟩. Gluing at each of the two ends gives
the inner products of contractions in `Snake`. The second identity
and non-degeneracy (4.8) imply density of the union of the ranges
of J_t for t > 0. We obtain the antiunitary of (4.11) with

    𝒯̂_A x = lim_{t ↓ 0} J_t x,     J_t = 𝒯̂_A Ĉ_A(t).

The expansion of the thermofield double at t = β/2 is used later
to characterize this antiunitary.
-/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace Wormholes.TracePairingData.KetBordisms

universe h

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {partitionFunction : PartitionFunction reflection} (kets : KetBordisms spatial disjointUnion cylinders)
  (evolution : EuclideanEvolution.{h} spatial partitionFunction cylinders)
    (V : EuclideanEvolution.Factorization evolution disjointUnion)

/-- The two inner product identities for contractions of cylinder states.
Here we deduce the analytic consequences. Gluing the cylinders
proves these identities separately. -/
structure Snake : Prop where
  forward : ∀ A s t, 0 < s → 0 < t → ∀ x y : evolution.stateSpace A,
    inner ℂ (kets.contraction evolution V A s x) (kets.contraction evolution V A t y) =
      inner ℂ (evolution.op (cylinders.cyl A (s + t)) y) x
  reverse : ∀ A s t, 0 < s → 0 < t → ∀ x y : evolution.stateSpace (kets.bar A),
    inner ℂ (kets.reverseContraction evolution V A s x) (kets.reverseContraction evolution V A t y) =
      inner ℂ (evolution.op (cylinders.cyl (kets.bar A) (s + t)) y) x

variable (hSnake : kets.Snake evolution V)

include hSnake

/-- Contracting both ways with |C_A(t)⟩ gives Ĉ_{Ā}(2t) on ℋ̃_{Ā}. -/
theorem contraction_reverseContraction (A : Obj) {t : ℝ} (ht : 0 < t)
    (y : evolution.stateSpace (kets.bar A)) :
    kets.contraction evolution V A t (kets.reverseContraction evolution V A t y) =
      evolution.op (cylinders.cyl (kets.bar A) (t + t)) y := by
  apply ext_inner_left ℂ
  intro z
  calc
    inner ℂ z (kets.contraction evolution V A t (kets.reverseContraction evolution V A t y)) =
        inner ℂ (kets.reverseContraction evolution V A t y) (kets.reverseContraction evolution V A t z) :=
      ket_compat (V.pure A (kets.bar A)) (kets.cylinderState evolution A t)
        (kets.reverseContraction evolution V A t y) z
    _ = inner ℂ (evolution.op (cylinders.cyl (kets.bar A) (t + t)) z) y :=
      hSnake.reverse A t t ht ht y z
    _ = inner ℂ z (evolution.op (cylinders.cyl (kets.bar A) (t + t)) y) := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← evolution.adjoint,
        cylinders.self (kets.bar A) (t + t) (add_pos ht ht)]

/-- By (4.8) on Ā, the union of the ranges of J_t over t > 0 is dense. -/
theorem dense_contraction_ranges (A : Obj) :
    Dense {z : evolution.stateSpace (kets.bar A) |
      ∃ t : ℝ, 0 < t ∧ z ∈ Set.range (kets.contraction evolution V A t)} := by
  intro y
  apply mem_closure_of_tendsto (evolution.nondegenerate (kets.bar A) y)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [hpos] with t ht
  refine ⟨t / 2, half_pos ht, kets.reverseContraction evolution V A (t / 2) y, ?_⟩
  simpa only [add_halves] using
    kets.contraction_reverseContraction evolution V hSnake A (half_pos ht) y

/-- There is an antiunitary 𝒯̂_A such that J_t = 𝒯̂_A Ĉ_A(t) for t > 0
and J_t x tends to 𝒯̂_A x as t ↓ 0. -/
theorem exists_antiunitary (A : Obj) :
    ∃ j : evolution.stateSpace A ≃ₗᵢ⋆[ℂ] evolution.stateSpace (kets.bar A),
      (∀ t : ℝ, 0 < t → ∀ x : evolution.stateSpace A,
        kets.contraction evolution V A t x = j (evolution.op (cylinders.cyl A t) x)) ∧
      (∀ x : evolution.stateSpace A, Tendsto (fun t => kets.contraction evolution V A t x)
        (𝓝[>] 0) (𝓝 (j x))) := by
  apply Wormholes.exists_antiunitary_of_conjugate_cylinders
    (fun t => evolution.op (cylinders.cyl A t)) (kets.contraction evolution V A) (evolution.nondegenerate A)
    ?_ ?_ (hSnake.forward A) ?_ (kets.dense_contraction_ranges evolution V hSnake A)
  · intro s t hs ht
    rw [cylinders.add A s t hs ht, evolution.comp]
  · intro t ht
    change (evolution.op (cylinders.cyl A t)).adjoint = evolution.op (cylinders.cyl A t)
    rw [← evolution.adjoint, cylinders.self A t ht]
  · intro s t hs ht x
    exact kets.contraction_cylinder evolution V A hs ht x

/-- The antiunitary 𝒯̂_A of (4.11). -/
def antiunitary (A : Obj) : evolution.stateSpace A ≃ₗᵢ⋆[ℂ] evolution.stateSpace (kets.bar A) :=
  Classical.choose (kets.exists_antiunitary evolution V hSnake A)

theorem contraction_eq_antiunitary_cylinder (A : Obj) {t : ℝ} (ht : 0 < t)
    (x : evolution.stateSpace A) :
    kets.contraction evolution V A t x =
      kets.antiunitary evolution V hSnake A (evolution.op (cylinders.cyl A t) x) :=
  (Classical.choose_spec (kets.exists_antiunitary evolution V hSnake A)).1 t ht x

theorem tendsto_contraction (A : Obj) (x : evolution.stateSpace A) :
    Tendsto (fun t => kets.contraction evolution V A t x) (𝓝[>] 0)
      (𝓝 (kets.antiunitary evolution V hSnake A x)) :=
  (Classical.choose_spec (kets.exists_antiunitary evolution V hSnake A)).2 x

/-- 𝒯̂_A intertwines Ĉ_A(t) and Ĉ_{Ā}(t). -/
theorem antiunitary_cylinder (A : Obj) (t : ℝ) (ht : 0 < t) (x : evolution.stateSpace A) :
    evolution.op (cylinders.cyl (kets.bar A) t) (kets.antiunitary evolution V hSnake A x) =
      kets.antiunitary evolution V hSnake A (evolution.op (cylinders.cyl A t) x) := by
  apply tendsto_nhds_unique
    ((evolution.op (cylinders.cyl (kets.bar A) t)).continuous.continuousAt.tendsto.comp
      (kets.tendsto_contraction evolution V hSnake A x))
  apply (kets.tendsto_contraction evolution V hSnake A (evolution.op (cylinders.cyl A t) x)).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  change kets.contraction evolution V A s (evolution.op (cylinders.cyl A t) x) =
    evolution.op (cylinders.cyl (kets.bar A) t) (kets.contraction evolution V A s x)
  rw [kets.contraction_cylinder evolution V A hs ht, kets.cylinder_contraction evolution V A hs ht]

/-- Let the first parameter in the contraction identity tend to zero to compute ⟨𝒯̂_A x, J_s y⟩. -/
theorem inner_antiunitary_contraction (A : Obj) {s : ℝ} (hs : 0 < s)
    (x y : evolution.stateSpace A) :
    inner ℂ (kets.antiunitary evolution V hSnake A x) (kets.contraction evolution V A s y) =
      inner ℂ (evolution.op (cylinders.cyl A s) y) x := by
  apply tendsto_nhds_unique
    ((kets.tendsto_contraction evolution V hSnake A x).inner tendsto_const_nhds)
  apply ((evolution.nondegenerate A (evolution.op (cylinders.cyl A s) y)).inner tendsto_const_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [hSnake.forward A t s ht hs x y, cylinders.add A t s ht hs, evolution.comp,
    ContinuousLinearMap.comp_apply]

/-- The reconstructed antiunitary reverses the complex inner product. -/
theorem inner_antiunitary (A : Obj) (x y : evolution.stateSpace A) :
    inner ℂ (kets.antiunitary evolution V hSnake A x) (kets.antiunitary evolution V hSnake A y) =
      inner ℂ y x := by
  apply tendsto_nhds_unique
    (tendsto_const_nhds.inner (kets.tendsto_contraction evolution V hSnake A y))
  apply ((evolution.nondegenerate A y).inner tendsto_const_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (kets.inner_antiunitary_contraction evolution V hSnake A hs x y).symm

/-- ⟨y ⊗ 𝒯̂_A x, |C_A(s)⟩⟩ = ⟨y, Ĉ_A(s)x⟩ for s > 0. -/
theorem antiunitary_coefficient (A : Obj) (s : ℝ) (hs : 0 < s)
    (x y : evolution.stateSpace A) :
    inner ℂ (V.pure A (kets.bar A) y (kets.antiunitary evolution V hSnake A x))
      (evolution.op (kets.ketBordism A A (cylinders.cyl A s)) evolution.one) =
        inner ℂ y (evolution.op (cylinders.cyl A s) x) := by
  change inner ℂ (V.pure A (kets.bar A) y (kets.antiunitary evolution V hSnake A x))
    (kets.cylinderState evolution A s) = _
  rw [← kets.inner_contraction evolution V A s y (kets.antiunitary evolution V hSnake A x),
    kets.contraction_eq_antiunitary_cylinder evolution V hSnake A hs y,
    kets.inner_antiunitary evolution V hSnake A x (evolution.op (cylinders.cyl A s) y)]
  rw [← ContinuousLinearMap.adjoint_inner_right, ← evolution.adjoint, cylinders.self A s hs]

/-- Use the two contraction identities and the tensor product to
obtain the ket and matrix coefficient formulas for every bordism. -/
def realization (A B : Obj) : evolution.HomKetData A B :=
  kets.homKetData evolution V (kets.antiunitary evolution V hSnake)
    (kets.antiunitary_cylinder evolution V hSnake) (kets.antiunitary_coefficient evolution V hSnake) A B

end Wormholes.TracePairingData.KetBordisms
