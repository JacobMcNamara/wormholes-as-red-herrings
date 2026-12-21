module

public import Wormholes.CylinderAntiunitary

/-!
# Naturality of 𝒯̂ for all bordisms

For f ∶ A → B use the bordism identity obtained by applying
C_B(t) ⊔ (f̄)† to |C_B(t)⟩_Bord. Evaluate matrix coefficients and
let t ↓ 0 using (4.8). This proves that 𝒯̂ intertwines the
operator of f with the operator of its conjugate.
-/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace Wormholes.TracePairingData.KetBordisms

universe h

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {partitionFunction : PartitionFunction reflection} (kets : KetBordisms spatial disjointUnion cylinders)

/-- Conjugation on bordisms and the identity
(C_B(t) ⊔ (f̄)†) ∘ |C_B(t)⟩_Bord = |C_B(2t) ∘ f⟩_Bord. -/
structure ConjugateData where
  conj : ∀ {A B}, bordisms.Hom A B → bordisms.Hom (kets.bar A) (kets.bar B)
  slide : ∀ {A B} (f : bordisms.Hom A B) (t : ℝ), 0 < t →
    bordisms.comp (disjointUnion.pair (cylinders.cyl B t) (bordisms.dag (conj f)))
      (kets.ketBordism B B (cylinders.cyl B t)) =
      kets.ketBordism A B (bordisms.comp (cylinders.cyl B (t + t)) f)

namespace ConjugateData

variable {kets} (conjugationData : kets.ConjugateData) (evolution : EuclideanEvolution.{h} spatial
  partitionFunction cylinders)
  (V : EuclideanEvolution.Factorization evolution disjointUnion) (h : kets.Snake evolution V) {A B : Obj}

/-- Evaluating the geometric slide on a pure tensor gives the intertwining
coefficient identity with one remaining positive cylinder. -/
theorem collared_coefficient (f : bordisms.Hom A B) {t : ℝ} (ht : 0 < t)
    (x : evolution.stateSpace A) (y : evolution.stateSpace B) :
    inner ℂ (evolution.op (conjugationData.conj f) (kets.antiunitary evolution V h A x))
      (kets.antiunitary evolution V h B (evolution.op (cylinders.cyl B (t + t)) y)) =
        inner ℂ y (evolution.op (cylinders.cyl B (t + t)) (evolution.op f x)) := by
  calc
    _ = inner ℂ (evolution.op (conjugationData.conj f) (kets.antiunitary evolution V h A x))
        (kets.contraction evolution V B t (evolution.op (cylinders.cyl B t) y)) := by
      rw [kets.contraction_eq_antiunitary_cylinder evolution V h B ht,
        cylinders.add B t t ht ht, evolution.comp, ContinuousLinearMap.comp_apply]
    _ = inner ℂ (V.pure B (kets.bar B) (evolution.op (cylinders.cyl B t) y)
        (evolution.op (conjugationData.conj f) (kets.antiunitary evolution V h A x)))
          (kets.cylinderState evolution B t) :=
      kets.inner_contraction evolution V B t _ _
    _ = inner ℂ (V.pure B (kets.bar A) y (kets.antiunitary evolution V h A x))
        (evolution.op (disjointUnion.pair (cylinders.cyl B t) (bordisms.dag (conjugationData.conj f)))
          (kets.cylinderState evolution B t)) := by
      rw [← ContinuousLinearMap.adjoint_inner_left, ← evolution.adjoint,
        disjointUnion.dagger, cylinders.self B t ht, bordisms.invol, V.naturality]
    _ = inner ℂ (V.pure B (kets.bar A) y (kets.antiunitary evolution V h A x))
        (evolution.op (kets.ketBordism A B (bordisms.comp (cylinders.cyl B (t + t)) f)) evolution.one) := by
      simp only [cylinderState]
      rw [← ContinuousLinearMap.comp_apply, ← evolution.comp, conjugationData.slide f t ht]
    _ = inner ℂ y (evolution.op (bordisms.comp (cylinders.cyl B (t + t)) f) x) :=
      ((kets.realization evolution V h A B).matrix_coeff (bordisms.comp (cylinders.cyl B (t + t)) f) x y).symm
    _ = inner ℂ y (evolution.op (cylinders.cyl B (t + t)) (evolution.op f x)) := by
      rw [evolution.comp, ContinuousLinearMap.comp_apply]

/-- Removing the positive cylinder proves all matrix coefficients of
conjugate-arrow naturality. -/
theorem coefficient (f : bordisms.Hom A B) (x : evolution.stateSpace A) (y : evolution.stateSpace B) :
    inner ℂ (evolution.op (conjugationData.conj f) (kets.antiunitary evolution V h A x))
      (kets.antiunitary evolution V h B y) =
      inner ℂ y (evolution.op f x) := by
  have hr : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have htwo : Tendsto (fun t : ℝ => t + t) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa only [zero_add] using hr.add hr, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact add_pos ht ht
  apply tendsto_nhds_unique
    (tendsto_const_nhds.inner
      ((kets.antiunitary evolution V h B).continuous.continuousAt.tendsto.comp
        ((evolution.nondegenerate B y).comp htwo)))
  apply (tendsto_const_nhds.inner ((evolution.nondegenerate B (evolution.op f x)).comp htwo)).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (conjugationData.collared_coefficient evolution V h f ht x y).symm

/-- The canonical antiunitary intertwines every bordism with its geometric
conjugate, as a consequence of the slide and the reconstructed cylinder limit. -/
theorem antiunitary_natural (f : bordisms.Hom A B) (x : evolution.stateSpace A) :
    evolution.op (conjugationData.conj f) (kets.antiunitary evolution V h A x) =
      kets.antiunitary evolution V h B (evolution.op f x) := by
  apply ext_inner_right ℂ
  intro z
  obtain ⟨y, rfl⟩ := (kets.antiunitary evolution V h B).surjective z
  rw [conjugationData.coefficient evolution V h, kets.inner_antiunitary]

end ConjugateData
end Wormholes.TracePairingData.KetBordisms
