module

public import Wormholes.CylinderStates
public import Wormholes.KetContraction

/-!
# Contracting the state prepared by a cylinder

The state `cylinderState A s` is prepared by |C_A(s)⟩_Bord
on A ⊔ Ā. At s = β/2 this is the thermofield double. Contracting
either factor against a vector gives an antilinear operator. The
two operators are related by the inner product. Partial composition
with further cylinders and the strong limit (4.8) give the identities
below. The antiunitary 𝒯̂ has yet to be constructed at this stage.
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

/-- The state |C_A(s)⟩ on A ⊔ Ā for s > 0. -/
def cylinderState (A : Obj) (s : ℝ) : evolution.stateSpace (disjointUnion.obj A (kets.bar A)) :=
  evolution.op (kets.ketBordism A A (cylinders.cyl A s)) evolution.one

/-- The isometric map from ℋ_{B ⊔ Ā} to ℋ̃_{B ⊔ Ā}
sending each ket to the corresponding prepared state. -/
def ketStateEmbedding (A B : Obj) : bordisms.HSHom partitionFunction A B →ₗᵢ[ℂ] evolution.stateSpace
    (disjointUnion.obj B (kets.bar A)) :=
  realizationEmbedding (bordisms.homKernel partitionFunction A B)
    (fun f => evolution.op (kets.ketBordism A B f) evolution.one)
    (fun f g => by simpa only [bordisms.homKernel_value] using kets.inner_ketBordism evolution f g)

@[simp]
theorem ketStateEmbedding_ket {A B : Obj} (f : bordisms.Hom A B) :
    kets.ketStateEmbedding evolution A B (bordisms.ket partitionFunction f) = evolution.op (kets.ketBordism
      A B f) evolution.one :=
  realizationEmbedding_ket _ _ _ f

/-- Continuity for positive parameters follows from continuity of
the universal cylinder kets and the isometric embedding. -/
theorem continuous_cylinderState (A : Obj) : ContinuousOn (kets.cylinderState evolution A) (Ioi (0 : ℝ)) := by
  have H := (kets.ketStateEmbedding evolution A A).continuous.comp_continuousOn
    (continuous_cylinder_ket partitionFunction cylinders A)
  change ContinuousOn (fun s => evolution.op (kets.ketBordism A A (cylinders.cyl A s)) evolution.one) _
  simpa only [Function.comp_def, kets.ketStateEmbedding_ket] using H

/-- Contract the ℋ̃_A factor of |C_A(s)⟩ ∈ ℋ̃_A ⊗ ℋ̃_{Ā}. -/
def contraction (A : Obj) (s : ℝ) : evolution.stateSpace A →L⋆[ℂ] evolution.stateSpace (kets.bar A) :=
  ketJ (V.pure A (kets.bar A)) (kets.cylinderState evolution A s)

/-- Contract the ℋ̃_{Ā} factor of the same cylinder state. -/
def reverseContraction (A : Obj) (s : ℝ) : evolution.stateSpace (kets.bar A) →L⋆[ℂ] evolution.stateSpace A :=
  ketK (V.pure A (kets.bar A)) (kets.cylinderState evolution A s)

theorem inner_contraction (A : Obj) (s : ℝ) (x : evolution.stateSpace A) (y : evolution.stateSpace
    (kets.bar A)) :
    inner ℂ y (kets.contraction evolution V A s x) =
      inner ℂ (V.pure A (kets.bar A) x y) (kets.cylinderState evolution A s) :=
  inner_ketJ _ _ _ _

theorem inner_reverseContraction (A : Obj) (s : ℝ) (x : evolution.stateSpace A) (y : evolution.stateSpace
    (kets.bar A)) :
    inner ℂ x (kets.reverseContraction evolution V A s y) =
      inner ℂ (V.pure A (kets.bar A) x y) (kets.cylinderState evolution A s) :=
  inner_ketK _ _ _ _

/-- The matrix coefficients of the contraction are continuous for positive
parameters. -/
theorem continuousAt_inner_contraction (A : Obj) {s : ℝ} (hs : 0 < s)
    (x : evolution.stateSpace A) (y : evolution.stateSpace (kets.bar A)) :
    ContinuousAt (fun t => inner ℂ y (kets.contraction evolution V A t x)) s := by
  simp_rw [kets.inner_contraction evolution V]
  exact continuousAt_const.inner
    ((kets.continuous_cylinderState evolution A).continuousAt (Ioi_mem_nhds hs))

/-- Adjoining a cylinder at each end adds all three parameters. -/
theorem contraction_slide (A : Obj) {s u v : ℝ}
    (hs : 0 < s) (hu : 0 < u) (hv : 0 < v) (x : evolution.stateSpace A) :
    evolution.op (cylinders.cyl (kets.bar A) v) (kets.contraction evolution V A s (evolution.op
      (cylinders.cyl A u) x)) =
      kets.contraction evolution V A (s + u + v) x := by
  apply ext_inner_left ℂ
  intro y
  calc
    _ = inner ℂ (evolution.op (cylinders.cyl (kets.bar A) v) y)
        (kets.contraction evolution V A s (evolution.op (cylinders.cyl A u) x)) := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← evolution.adjoint,
        cylinders.self (kets.bar A) v hv]
    _ = inner ℂ (V.pure A (kets.bar A) (evolution.op (cylinders.cyl A u) x)
        (evolution.op (cylinders.cyl (kets.bar A) v) y)) (kets.cylinderState evolution A s) :=
      kets.inner_contraction evolution V A s _ _
    _ = inner ℂ (evolution.op (disjointUnion.pair (cylinders.cyl A u) (cylinders.cyl (kets.bar A) v))
        (V.pure A (kets.bar A) x y)) (kets.cylinderState evolution A s) := by
      rw [V.naturality]
    _ = inner ℂ (V.pure A (kets.bar A) x y)
        (evolution.op (disjointUnion.pair (cylinders.cyl A u) (cylinders.cyl (kets.bar A) v))
          (kets.cylinderState evolution A s)) := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← evolution.adjoint,
        disjointUnion.dagger, cylinders.self A u hu, cylinders.self (kets.bar A) v hv]
    _ = inner ℂ (V.pure A (kets.bar A) x y) (kets.cylinderState evolution A (s + u + v)) := by
      simp only [cylinderState]
      rw [← ContinuousLinearMap.comp_apply, ← evolution.comp, kets.slide _ s v hs hv,
        ← cylinders.add A u (s + v) hu (add_pos hs hv)]
      have he : u + (s + v) = s + u + v := by ring
      rw [he]
    _ = inner ℂ y (kets.contraction evolution V A (s + u + v) x) :=
      (kets.inner_contraction evolution V A _ x y).symm

/-- A cylinder on the input adds its parameter to that of the contraction. -/
theorem contraction_cylinder (A : Obj) {s u : ℝ} (hs : 0 < s) (hu : 0 < u)
    (x : evolution.stateSpace A) :
    kets.contraction evolution V A s (evolution.op (cylinders.cyl A u) x) = kets.contraction evolution V A (s +
      u) x := by
  apply ext_inner_left ℂ
  intro y
  apply tendsto_nhds_unique
    (tendsto_const_nhds.inner (evolution.nondegenerate (kets.bar A)
      (kets.contraction evolution V A s (evolution.op (cylinders.cyl A u) x))))
  have hshift : Tendsto (fun v : ℝ => s + u + v) (𝓝[>] 0) (𝓝 (s + u)) := by
    simpa only [add_zero] using
      (show Tendsto (fun _ : ℝ => s + u) (𝓝[>] 0) (𝓝 (s + u)) from
        tendsto_const_nhds).add
      (show Tendsto (fun v : ℝ => v) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)
  have H := (kets.continuousAt_inner_contraction evolution V A (add_pos hs hu) x y).tendsto.comp hshift
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with v hv
  exact congrArg (inner ℂ y) (kets.contraction_slide evolution V A hs hu hv x).symm

/-- A cylinder on the output adds its parameter to that of the contraction. -/
theorem cylinder_contraction (A : Obj) {s v : ℝ} (hs : 0 < s) (hv : 0 < v)
    (x : evolution.stateSpace A) :
    evolution.op (cylinders.cyl (kets.bar A) v) (kets.contraction evolution V A s x) =
      kets.contraction evolution V A (s + v) x := by
  apply ext_inner_left ℂ
  intro y
  apply tendsto_nhds_unique
    (tendsto_const_nhds.inner
      ((evolution.op (cylinders.cyl (kets.bar A) v)).continuous.continuousAt.tendsto.comp
        ((kets.contraction evolution V A s).continuous.continuousAt.tendsto.comp (evolution.nondegenerate A x))))
  have hshift : Tendsto (fun u : ℝ => s + u + v) (𝓝[>] 0) (𝓝 (s + v)) := by
    simpa only [add_zero] using
      ((show Tendsto (fun _ : ℝ => s) (𝓝[>] 0) (𝓝 s) from tendsto_const_nhds).add
        (show Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)).add
      (show Tendsto (fun _ : ℝ => v) (𝓝[>] 0) (𝓝 v) from tendsto_const_nhds)
  have H := (kets.continuousAt_inner_contraction evolution V A (add_pos hs hv) x y).tendsto.comp hshift
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact congrArg (inner ℂ y) (kets.contraction_slide evolution V A hs hu hv x).symm

end Wormholes.TracePairingData.KetBordisms
