module

public import Wormholes.GeometricAction
public import Wormholes.FunctorialQFT
public import HilbertKernel.MinimalRealization

/-!
# The action of unitary isomorphisms is determined by the bordism operators

Let u ∶ A → B be a unitary isomorphism. On the image of the
operator of f ∶ X → A, the required operator û takes F(f)x to
F(u ∘ f)x. Changing both identifications of the common boundary
in a gluing preserves all inner products of such vectors.
Non-degeneracy (4.8) gives density on both sides. This uses no
tensor product or 𝒯̂, and u need not preserve the chosen time
translations.
-/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace Wormholes.TracePairingData

universe h i

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {partitionFunction : PartitionFunction reflection}
    {boundaryOps : BoundaryOps.{i} kets}
  {A B C E X : Obj}

namespace EuclideanEvolution

variable (evolution : EuclideanEvolution.{h} spatial partitionFunction cylinders)
  (L : boundaryOps.BoundaryAction)

include L in
/-- For density in the target use cylinders at B with the outgoing identification changed by u⁻¹. -/
theorem existsUnique_relabel (u : boundaryOps.Iso A B) :
    ∃! e : evolution.stateSpace A ≃ₗᵢ[ℂ] evolution.stateSpace B,
      ∀ {X} (f : bordisms.Hom X A) (x : evolution.stateSpace X), e (evolution.op f x) =
        evolution.op (boundaryOps.post u f) x := by
  let I := Σ X, bordisms.Hom X A × evolution.stateSpace X
  let a : I → evolution.stateSpace A := fun ⟨_, f, x⟩ => evolution.op f x
  let b : I → evolution.stateSpace B := fun ⟨_, f, x⟩ => evolution.op (boundaryOps.post u f) x
  have ha : (Submodule.span ℂ (Set.range a)).topologicalClosure = ⊤ := by
    apply top_unique
    intro x _
    apply (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (evolution.nondegenerate A x)
    exact Eventually.of_forall fun t => Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨⟨A, cylinders.cyl A t, x⟩, rfl⟩)
  have hb : (Submodule.span ℂ (Set.range b)).topologicalClosure = ⊤ := by
    apply top_unique
    intro y _
    apply (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (evolution.nondegenerate B y)
    refine Eventually.of_forall fun t => Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨⟨B, boundaryOps.post (L.inv u) (cylinders.cyl B t), y⟩, ?_⟩)
    simp only [b, L.post_post_inv]
  have hgram : ∀ i j, inner ℂ (a i) (a j) = inner ℂ (b i) (b j) := by
    rintro ⟨Y, f, x⟩ ⟨W, g, y⟩
    have h := L.comp_relabel u (bordisms.dag f) g
    unfold BoundaryOps.pre at h
    rw [bordisms.invol] at h
    dsimp only [a, b]
    rw [← ContinuousLinearMap.adjoint_inner_right, ← evolution.adjoint,
      ← ContinuousLinearMap.comp_apply, ← evolution.comp,
      ← ContinuousLinearMap.adjoint_inner_right (evolution.op (boundaryOps.post u f)), ← evolution.adjoint,
      ← ContinuousLinearMap.comp_apply, ← evolution.comp, h]
  obtain ⟨e, he, hu⟩ := HilbertKernel.existsUnique_minimalRealizationEquiv a b ha hb hgram
  refine ⟨e, fun {X} f x => he ⟨X, f, x⟩, fun e' he' => hu e' ?_⟩
  rintro ⟨X, f, x⟩
  exact he' f x

/-- The unique unitary on Hilbert spaces implementing the given change of boundary identification. -/
def relabel (u : boundaryOps.Iso A B) : evolution.stateSpace A ≃ₗᵢ[ℂ] evolution.stateSpace B :=
  (evolution.existsUnique_relabel L u).choose

theorem relabel_op (u : boundaryOps.Iso A B) (f : bordisms.Hom X A) (x : evolution.stateSpace X) :
    evolution.relabel L u (evolution.op f x) = evolution.op (boundaryOps.post u f) x :=
  (evolution.existsUnique_relabel L u).choose_spec.1 f x

theorem tendsto_relabel (u : boundaryOps.Iso A B) (x : evolution.stateSpace A) :
    Tendsto (fun t => evolution.op (boundaryOps.post u (cylinders.cyl A t)) x)
      (𝓝[>] (0 : ℝ)) (𝓝 (evolution.relabel L u x)) := by
  simpa only [Function.comp_def, evolution.relabel_op L] using
    (evolution.relabel L u).continuous.continuousAt.tendsto.comp (evolution.nondegenerate A x)

theorem relabel_ident (A : Obj) (x : evolution.stateSpace A) :
    evolution.relabel L (boundaryOps.ident A) x = x := by
  apply tendsto_nhds_unique (evolution.tendsto_relabel L (boundaryOps.ident A) x)
  simpa only [L.ident] using evolution.nondegenerate A x

theorem relabel_comp (u : boundaryOps.Iso B C) (v : boundaryOps.Iso A B) (x : evolution.stateSpace A) :
    evolution.relabel L (boundaryOps.comp u v) x = evolution.relabel L u (evolution.relabel L v x) := by
  apply tendsto_nhds_unique (evolution.tendsto_relabel L (boundaryOps.comp u v) x)
  simpa only [Function.comp_def, evolution.relabel_op, L.comp] using
    (evolution.relabel L u).continuous.continuousAt.tendsto.comp (evolution.tendsto_relabel L v x)

/-- Naturality of disjoint union extends to the recovered unitaries. -/
theorem relabel_pair (V : evolution.Factorization disjointUnion) (u : boundaryOps.Iso A B)
    (v : boundaryOps.Iso C E)
    (x : evolution.stateSpace A) (y : evolution.stateSpace C) :
    evolution.relabel L (boundaryOps.pair u v) (V.pure A C x y) =
      V.pure B E (evolution.relabel L u x) (evolution.relabel L v y) := by
  have h := (V.pure A C).continuous₂.continuousAt.tendsto.comp
    ((evolution.nondegenerate A x).prodMk_nhds (evolution.nondegenerate C y))
  apply tendsto_nhds_unique ((evolution.relabel L (boundaryOps.pair u v)).continuous.continuousAt.tendsto.comp h)
  apply ((V.pure B E).continuous₂.continuousAt.tendsto.comp
    ((evolution.tendsto_relabel L u x).prodMk_nhds (evolution.tendsto_relabel L v y))).congr'
  apply Eventually.of_forall
  intro t
  simp only [Function.comp_apply, Function.uncurry, ← V.naturality, evolution.relabel_op, L.pair]

theorem relabel_even (V : evolution.GradedFactorization disjointUnion) (u : boundaryOps.Iso A B)
    (x : evolution.stateSpace A) :
    (V.grade B).parity (evolution.relabel L u x) = evolution.relabel L u ((V.grade A).parity x) := by
  apply tendsto_nhds_unique
    ((V.grade B).parity.continuous.continuousAt.tendsto.comp (evolution.tendsto_relabel L u x))
  apply (evolution.tendsto_relabel L u ((V.grade A).parity x)).congr'
  exact Eventually.of_forall fun t => (V.even_op (boundaryOps.post u (cylinders.cyl A t)) x).symm

end EuclideanEvolution

/-- In a functorial QFT the action of unitary isomorphisms is fixed by the action of bordisms. -/
theorem FunctorialQFT.map_eq_relabel (𝒵 : FunctorialQFT.{h} boundaryOps partitionFunction)
    (L : boundaryOps.BoundaryAction)
    (u : boundaryOps.Iso A B) : 𝒵.map u = 𝒵.evolution.relabel L u :=
  (𝒵.evolution.existsUnique_relabel L u).unique (fun f x => (𝒵.post u f x).symm)
    (𝒵.evolution.relabel_op L u)

end Wormholes.TracePairingData
