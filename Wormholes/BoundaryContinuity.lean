module

public import Wormholes.BordismFamilies
public import Wormholes.BUDisjointTransport
public import Wormholes.TFDCylinderInjective
import EuclideanSemigroup.Injectivity
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Strong continuity in Proposition B.8

Let u(x) ∶ A → B vary among the unitary isomorphisms and fix
s > 0. In the spirit of (B.18)–(B.19), consider the trace pairing
of u(x) ∘ C_A(s) with u(y) ∘ C_A(s). Here we take continuity of
its value under ζ as the hypothesis. We prove that this is
equivalent to strong continuity on every 𝒞_BU^HS(Y → A).
We deduce strong continuity on the universal Hilbert space ℋ_A
and on ℋ̃_A for a given QFT.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData

open scoped Topology

private theorem continuous_of_injective {X H V : Type*} [TopologicalSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (u : X → H ≃ₗᵢ[ℂ] V) (T : H →L[ℂ] H) (ha : T.adjoint = T)
    (hi : Function.Injective T) (h : ∀ w, Continuous (fun x => u x (T w)))
    (v : H) : Continuous (fun x => u x v) := by
  have hk : T.ker = ⊥ := LinearMap.ker_eq_bot.mpr hi
  have hd : Dense (Set.range T) := by
    change Dense (T.range : Set H)
    rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_orthogonal_eq_closure,
      ContinuousLinearMap.orthogonal_range, ha, hk, Submodule.bot_orthogonal_eq_top]
  have he : Equicontinuous (fun x : X => fun w : H => u x w) :=
    (LipschitzWith.uniformEquicontinuous _ 1 fun x => (u x).isometry.lipschitzWith).equicontinuous
  rw [continuous_iff_continuousAt]
  intro x
  have hc := he.isClosed_setOfPred_tendsto (l := 𝓝 x) (u x).continuous
  refine hc.closure_subset_iff.mpr ?_ (hd v)
  rintro _ ⟨w,rfl⟩
  exact (h w).continuousAt

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders :
    bordisms.CylinderSemigroup} {kets : KetBordisms spatial disjointUnion cylinders}
  {boundaryOps : BoundaryOps kets} {partitionFunction : PartitionFunction reflection} {A B : Obj}
  {X : Type*} [TopologicalSpace X] (u : X → boundaryOps.Iso A B)
  {s : ℝ} (hs : 0 < s)

local notation "m" => fun x => boundaryOps.post (u x) (cylinders.cyl A s)

namespace BoundaryOps

/-- Joint continuity in (x,y) of the scalar obtained by (3.32), at fixed s. -/
def ContinuousCylinderPairing (partitionFunction : PartitionFunction reflection) (s : ℝ) : Prop :=
  Continuous fun p : X × X =>
    partitionFunction.ζ (bordisms.tracePairing (boundaryOps.post (u p.1) (cylinders.cyl A s))
      (boundaryOps.post (u p.2) (cylinders.cyl A s)))

theorem ContinuousCylinderPairing.ket (h : ContinuousCylinderPairing u partitionFunction s) :
    Continuous fun x => bordisms.ket partitionFunction (m x) := by
  apply (bordisms.homKernel partitionFunction A B).continuous_ket_family (m)
  simpa only [ContinuousCylinderPairing, bordisms.homKernel_value] using h

variable (ketBoundaryIsos : boundaryOps.KetBoundaryIsos) (gluing : boundaryOps.Gluing) (traceFolds :
  bordisms.TraceFolds)

include hs traceFolds gluing

/-- The single closed test is equivalent to strong continuity on the
entire simultaneous regular representation. -/
theorem continuous_post_iff :
    (∀ Y (v : bordisms.HSHom partitionFunction Y A), Continuous (fun x => ketBoundaryIsos.postUnitary
      partitionFunction Y (u x) v)) ↔
      ContinuousCylinderPairing u partitionFunction s := by
  constructor
  · intro h
    have hc := h A (bordisms.ket partitionFunction (cylinders.cyl A s))
    have hp := (hc.comp (continuous_fst (Y := X))).inner (𝕜 := ℂ) (hc.comp continuous_snd)
    simpa only [ContinuousCylinderPairing, Function.comp_def, ketBoundaryIsos.postUnitary_ket,
      ket, PositiveKernel.inner_ket, bordisms.homKernel_value] using hp
  intro h Y v
  apply continuous_of_injective (fun x => ketBoundaryIsos.postUnitary partitionFunction Y (u x))
    (left partitionFunction traceFolds Y (cylinders.cyl A s))
  · rw [left_adjoint, cylinders.self A s hs]
  · refine EuclideanSemigroup.injective (fun t => left partitionFunction traceFolds Y (cylinders.cyl A t)) ?_ ?_
      (left_cylinder_strong partitionFunction traceFolds cylinders Y A) s hs
    · intro t r ht hr
      rw [cylinders.add A t r ht hr, left_comp, ContinuousLinearMap.mul_def]
    · intro t ht
      change (left partitionFunction traceFolds Y (cylinders.cyl A t)).adjoint =
        left partitionFunction traceFolds Y (cylinders.cyl A t)
      rw [left_adjoint, cylinders.self A t ht]
  · intro w
    simp only [left, ketBoundaryIsos.postUnitary_compose partitionFunction gluing traceFolds,
      ketBoundaryIsos.postUnitary_ket]
    exact ((compose partitionFunction traceFolds Y A B).flip w).continuous.comp (h.ket u)

/-- Strong continuity of the action in (B.18) on the universal Hilbert spaces. -/
theorem continuous_postFillingUnitary (h : ContinuousCylinderPairing u partitionFunction s)
    (v : (partitionFunction.kernel A).Hilbert) :
    Continuous fun x => postFillingUnitary ketBoundaryIsos partitionFunction (u x) v :=
  (spatial.preparationUnitary partitionFunction B).continuous.comp
    ((continuous_post_iff u hs ketBoundaryIsos gluing traceFolds).mpr h spatial.empty
      ((spatial.preparationUnitary partitionFunction A).symm v))

end BoundaryOps

include hs in
/-- The same test gives strong continuity even in the charged sectors. -/
theorem FunctorialQFT.continuous_map (𝒵 : FunctorialQFT boundaryOps partitionFunction)
    (L : boundaryOps.GluingIdentities) (twistLaws : boundaryOps.TwistLaws)
    (h : BoundaryOps.ContinuousCylinderPairing u partitionFunction s) (v : 𝒵.evolution.stateSpace A) :
    Continuous fun x => 𝒵.map (u x) v := by
  refine continuous_of_injective (fun x => 𝒵.map (u x)) (𝒵.evolution.op (cylinders.cyl A s)) ?_
    (𝒵.evolution.cylinder_injective A s hs) ?_ v
  · rw [← 𝒵.evolution.adjoint, cylinders.self A s hs]
  intro w
  have hc : Continuous (fun x => 𝒵.evolution.op (m x)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have he := Metric.tendsto_nhds.mp ((h.ket u).continuousAt (x := x)).tendsto ε hε
    exact he.mono fun y hy => (𝒵.op_dist_le_ket_dist L twistLaws (m y) (m x)).trans_lt hy
  simp only [← 𝒵.post]
  exact hc.clm_apply continuous_const

end Wormholes.TracePairingData
