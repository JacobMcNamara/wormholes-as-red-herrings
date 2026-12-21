module

public import Wormholes.UnitaryIntertwiners
public import Wormholes.DoubleConjugation

/-!
# Unitaries induced by boundary isomorphisms

Suppose a family of bordisms from A to B satisfies the gluing
identities of cylinders with a changed boundary identification.
The two compositions with the dagger give cylinders on A and B,
and adjoining C_A(t) adds t to the parameter. The corresponding
operators have a strong limit giving a unitary from ℋ̃_A to ℋ̃_B.
Applied to the specified identification with the double conjugate,
this relates the induced unitary to the square of 𝒯̂.
-/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace Wormholes.TracePairingData

universe h k

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {partitionFunction : PartitionFunction reflection} {cylinders :
    bordisms.CylinderSemigroup}
  {A B : Obj}

/-- Bordisms from A to B satisfying the identities for a boundary
isomorphism composed with C_A(t), for t > 0. -/
structure CollaredRelabeling (cylinders : bordisms.CylinderSemigroup) (A B : Obj) where
  arrow : ℝ → bordisms.Hom A B
  source : ∀ s t, 0 < s → 0 < t →
    bordisms.comp (bordisms.dag (arrow s)) (arrow t) = cylinders.cyl A (s + t)
  target : ∀ s t, 0 < s → 0 < t →
    bordisms.comp (arrow s) (bordisms.dag (arrow t)) = cylinders.cyl B (s + t)
  add : ∀ s t, 0 < s → 0 < t →
    arrow (s + t) = bordisms.comp (arrow s) (cylinders.cyl A t)

namespace CollaredRelabeling

variable (I : CollaredRelabeling cylinders A B) (evolution : EuclideanEvolution.{h} spatial partitionFunction
  cylinders)

/-- The positive cylinders represent the identity relabeling. -/
def identity (cylinders : bordisms.CylinderSemigroup) (A : Obj) : CollaredRelabeling cylinders A A where
  arrow := cylinders.cyl A
  source s t hs ht := by rw [cylinders.self A s hs, ← cylinders.add A s t hs ht]
  target s t hs ht := by rw [cylinders.self A t ht, ← cylinders.add A s t hs ht]
  add := cylinders.add A

/-- Construct the unitary from the geometric collar identities and the
strong cylinder limit. Surjectivity uses the target dagger-product identity. -/
theorem exists_unitary :
    ∃ e : evolution.stateSpace A ≃ₗᵢ[ℂ] evolution.stateSpace B,
      (∀ t, 0 < t → ∀ x, evolution.op (I.arrow t) x = e (evolution.op (cylinders.cyl A t) x)) ∧
      (∀ x, Tendsto (fun t => evolution.op (I.arrow t) x) (𝓝[>] (0 : ℝ)) (𝓝 (e x))) := by
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hcross (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (x y : evolution.stateSpace A) :
      inner ℂ (evolution.op (I.arrow s) x) (evolution.op (I.arrow t) y) =
        inner ℂ (evolution.op (cylinders.cyl A s) x) (evolution.op (cylinders.cyl A t) y) := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← evolution.adjoint,
      ← ContinuousLinearMap.comp_apply, ← evolution.comp, I.source s t hs ht,
      cylinders.add A s t hs ht, evolution.comp, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_left, ← evolution.adjoint, cylinders.self A s hs]
  have hnorm (t : ℝ) (ht : 0 < t) (x : evolution.stateSpace A) :
      ‖evolution.op (I.arrow t) x‖ = ‖evolution.op (cylinders.cyl A t) x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
      hcross t t ht ht x x]
  have hdiff (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (x : evolution.stateSpace A) :
      ‖evolution.op (I.arrow s) x - evolution.op (I.arrow t) x‖ =
        ‖evolution.op (cylinders.cyl A s) x - evolution.op (cylinders.cyl A t) x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sub_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ),
      hnorm s hs x, hnorm t ht x, hcross s t hs ht x x]
  have hlim (x : evolution.stateSpace A) :
      ∃ y : evolution.stateSpace B, Tendsto (fun t => evolution.op (I.arrow t) x) (𝓝[>] (0 : ℝ)) (𝓝 y) := by
    rw [← cauchy_map_iff_exists_tendsto, cauchy_map_iff',
      tendsto_uniformity_iff_dist_tendsto_zero]
    have hc := (evolution.nondegenerate A x).cauchy_map
    rw [cauchy_map_iff', tendsto_uniformity_iff_dist_tendsto_zero] at hc
    apply hc.congr'
    filter_upwards [hpos.prod_mk hpos] with p hp
    simp only [dist_eq_norm]
    exact (hdiff p.1 p.2 hp.1 hp.2 x).symm
  choose u hu using hlim
  let f : evolution.stateSpace A →ₗ[ℂ] evolution.stateSpace B :=
    { toFun := u
      map_add' := by
        intro x y
        apply tendsto_nhds_unique (hu (x + y))
        simpa only [map_add] using (hu x).add (hu y)
      map_smul' := by
        intro c x
        apply tendsto_nhds_unique (hu (c • x))
        simpa only [map_smul, RingHom.id_apply] using (hu x).const_smul c }
  have hf (x : evolution.stateSpace A) : ‖f x‖ = ‖x‖ := by
    apply tendsto_nhds_unique (hu x).norm
    apply (evolution.nondegenerate A x).norm.congr'
    filter_upwards [hpos] with t ht
    exact (hnorm t ht x).symm
  let e : evolution.stateSpace A →ₗᵢ[ℂ] evolution.stateSpace B := { f with norm_map' := hf }
  have hfactor (t : ℝ) (ht : 0 < t) (x : evolution.stateSpace A) :
      evolution.op (I.arrow t) x = e (evolution.op (cylinders.cyl A t) x) := by
    have hl := (evolution.op (I.arrow t)).continuous.continuousAt.tendsto.comp (evolution.nondegenerate A x)
    apply tendsto_nhds_unique hl
    apply (hu (evolution.op (cylinders.cyl A t) x)).congr'
    filter_upwards [hpos] with s hs
    change evolution.op (I.arrow s) (evolution.op (cylinders.cyl A t) x) =
      evolution.op (I.arrow t) (evolution.op (cylinders.cyl A s) x)
    rw [← ContinuousLinearMap.comp_apply, ← evolution.comp, ← I.add s t hs ht,
      ← ContinuousLinearMap.comp_apply, ← evolution.comp, ← I.add t s ht hs, add_comm s t]
  have hclosed : IsClosed (Set.range e) := e.isometry.isClosedEmbedding.isClosed_range
  have htwo : Tendsto (fun t : ℝ => t + t) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    have hzero : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
      tendsto_id.mono_right nhdsWithin_le_nhds
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa only [zero_add] using hzero.add hzero, ?_⟩
    filter_upwards [hpos] with t ht
    exact add_pos ht ht
  have hsurj : Function.Surjective e := by
    intro y
    apply hclosed.mem_of_tendsto ((evolution.nondegenerate B y).comp htwo)
    filter_upwards [hpos] with t ht
    refine ⟨evolution.op (cylinders.cyl A t) (evolution.op (bordisms.dag (I.arrow t)) y), ?_⟩
    rw [← hfactor t ht, ← ContinuousLinearMap.comp_apply, ← evolution.comp, I.target t t ht ht]
    rfl
  exact ⟨LinearIsometryEquiv.ofSurjective e hsurj, hfactor, hu⟩

/-- The canonical unitary induced by the collared relabeling. -/
def unitary : evolution.stateSpace A ≃ₗᵢ[ℂ] evolution.stateSpace B := Classical.choose (I.exists_unitary
    evolution)

theorem arrow_eq_unitary_cylinder (t : ℝ) (ht : 0 < t) (x : evolution.stateSpace A) :
    evolution.op (I.arrow t) x = I.unitary evolution (evolution.op (cylinders.cyl A t) x) :=
  (Classical.choose_spec (I.exists_unitary evolution)).1 t ht x

theorem tendsto_arrow (x : evolution.stateSpace A) :
    Tendsto (fun t => evolution.op (I.arrow t) x) (𝓝[>] (0 : ℝ)) (𝓝 (I.unitary evolution x)) :=
  (Classical.choose_spec (I.exists_unitary evolution)).2 x

/-- The positive collar factorization uniquely determines the unitary. -/
theorem unitary_unique (u : evolution.stateSpace A ≃ₗᵢ[ℂ] evolution.stateSpace B)
    (hu : ∀ t, 0 < t → ∀ x, evolution.op (I.arrow t) x = u (evolution.op (cylinders.cyl A t) x)) :
    I.unitary evolution = u := by
  ext x
  apply tendsto_nhds_unique (I.tendsto_arrow evolution x)
  apply (u.continuous.continuousAt.tendsto.comp (evolution.nondegenerate A x)).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hu t ht x).symm

@[simp]
theorem identity_unitary (A : Obj) : (identity cylinders A).unitary evolution = LinearIsometryEquiv.refl ℂ
    (evolution.stateSpace A) := by
  ext x
  exact tendsto_nhds_unique ((identity cylinders A).tendsto_arrow evolution x) (evolution.nondegenerate A x)

/-- Natural unitary comparisons commute with the canonical identification. -/
theorem natural {evolution' : EuclideanEvolution.{k} spatial partitionFunction cylinders}
    (v : evolution.UnitaryIntertwiner evolution') (x : evolution.stateSpace A) :
    v.app B (I.unitary evolution x) = I.unitary evolution' (v.app A x) := by
  apply tendsto_nhds_unique
    ((v.app B).continuous.continuousAt.tendsto.comp (I.tendsto_arrow evolution x))
  apply (I.tendsto_arrow evolution' (v.app A x)).congr'
  exact Eventually.of_forall fun t => (v.natural A B (I.arrow t) x).symm

end CollaredRelabeling

namespace KetBordisms.DoubleData

variable {disjointUnion : bordisms.TensorData} {kets : KetBordisms spatial disjointUnion cylinders}
  (DD : DoubleData kets) (evolution : EuclideanEvolution.{h} spatial partitionFunction cylinders)
    (V : evolution.GradedFactorization disjointUnion)
  (hSnake : kets.Snake evolution V.toFactorization) (hEx : DD.ExchangeLaw evolution V)
  (A : Obj) (I : CollaredRelabeling cylinders A (kets.bar (kets.bar A)))
  (hI : ∀ t, 0 < t → I.arrow t = DD.double A t)

include hEx hI

/-- The square of the canonical conjugation is the unitary induced by the
specified geometric double-conjugate identification. -/
theorem double_conjugation_eq_unitary (x : evolution.stateSpace A) :
    kets.antiunitary evolution V.toFactorization hSnake (kets.bar A)
      (kets.antiunitary evolution V.toFactorization hSnake A x) = I.unitary evolution x := by
  have hl := (kets.antiunitary evolution V.toFactorization hSnake
    (kets.bar A)).continuous.continuousAt.tendsto.comp
    ((kets.antiunitary evolution V.toFactorization hSnake A).continuous.continuousAt.tendsto.comp
      (evolution.nondegenerate A x))
  apply tendsto_nhds_unique hl
  apply (I.tendsto_arrow evolution x).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [hI t ht]
  simpa only [Function.comp_apply] using DD.double_conjugation evolution V hSnake hEx A t ht x

/-- After identifying the double conjugate by its induced unitary, 𝒯̂
squares to the identity. -/
theorem 𝒯_square_relative (x : evolution.stateSpace A) :
    (I.unitary evolution).symm
      (kets.antiunitary evolution V.toFactorization hSnake (kets.bar A)
        (kets.antiunitary evolution V.toFactorization hSnake A x)) = x := by
  rw [DD.double_conjugation_eq_unitary evolution V hSnake hEx A I hI x]
  exact (I.unitary evolution).symm_apply_apply x

end KetBordisms.DoubleData
end Wormholes.TracePairingData
