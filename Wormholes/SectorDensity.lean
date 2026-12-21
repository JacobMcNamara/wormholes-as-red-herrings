module

public import Wormholes.Atomicity
public import Wormholes.LiftSum

/-!
# Density of the sector summands in the extended Hilbert space

Given a QFT, each minimal projector in 𝒜_A acts on ℋ̃_A. The
closed span of the images of these projectors is all of ℋ̃_A.
This proves the density needed to compare two decompositions (9.10).
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.EuclideanEvolution

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {partitionFunction : PartitionFunction reflection} {cylinders :
    bordisms.CylinderSemigroup}
  {evolution : EuclideanEvolution spatial partitionFunction cylinders}

/-- Membership in a closed subspace can be proved by checking every
component of the vector on minimal projections. -/
theorem mem_of_minimalProjectors (K : ∀ A B, evolution.HomKetData A B) (traceFolds : bordisms.TraceFolds)
    (A : Obj)
    (W : Submodule ℂ (evolution.stateSpace A)) (hc : IsClosed (W : Set (evolution.stateSpace A)))
      (x : evolution.stateSpace A)
    (h : ∀ p : bordisms.LeftFamily partitionFunction A A, ∀ hp : MinimalProjector partitionFunction traceFolds p,
      lift K hp.1.mem x ∈ W) : x ∈ W := by
  let leftFamily₁ : bordisms.LeftFamily partitionFunction A A := fun X => ContinuousLinearMap.id ℂ
    (bordisms.HSHom partitionFunction X A)
  have he : IsProjector partitionFunction traceFolds leftFamily₁ :=
    ⟨inBicommutant_id partitionFunction traceFolds A, fun _ _ => rfl, fun _ => ContinuousLinearMap.adjoint_id⟩
  obtain ⟨s, horth, hs, hleast⟩ := atomicity partitionFunction traceFolds cylinders he
  have hps : ∀ p ∈ s, IsProjector partitionFunction traceFolds p := fun p hp => (hs p hp).1.1
  have hj := projectorJoin_isProjector partitionFunction traceFolds s hps
  have hejoin : Under leftFamily₁ (projectorJoin partitionFunction s) :=
    hleast _ hj (fun _ hp => under_projectorJoin partitionFunction s hp)
  have hj_apply (X : Obj) (y : bordisms.HSHom partitionFunction X A) : projectorJoin partitionFunction s X y =
    y :=
    hejoin X y
  have hj_lift : lift K hj.mem = ContinuousLinearMap.id ℂ (evolution.stateSpace A) := by
    apply ext_on_op
    intro f y
    rw [lift_op, hj_apply, HomKetData.action_ket]
    rfl
  have hsum := hasSum_lift_projectorJoin traceFolds K s hps horth x
  have hmem (q : s) : lift K (hps q.val q.property).mem x ∈ W := by
    exact h q.val (hs q.val q.property).1
  have hx : lift K hj.mem x ∈ W := HasSum.mem hc hmem hsum
  simpa only [hj_lift, ContinuousLinearMap.id_apply] using hx

theorem lift_projector_fixed (K : ∀ A B, evolution.HomKetData A B)
    {traceFolds : bordisms.TraceFolds} {A : Obj} {leftFamily₂ : bordisms.LeftFamily partitionFunction A A}
      (hp : IsProjector partitionFunction traceFolds leftFamily₂) (x : evolution.stateSpace A) :
    lift K hp.mem (lift K hp.mem x) = lift K hp.mem x := by
  have hmap : (lift K hp.mem).comp (lift K hp.mem) = lift K hp.mem := by
    apply ext_on_op
    intro f y
    rw [ContinuousLinearMap.comp_apply, lift_op, lift_action, hp.idem]
  exact DFunLike.congr_fun hmap x

/-- A closed subspace containing the fixed space of every lifted minimal
projection is the whole realized Hilbert space. -/
theorem dense_sector_vectors (K : ∀ A B, evolution.HomKetData A B) (traceFolds : bordisms.TraceFolds) (A : Obj)
    (W : Submodule ℂ (evolution.stateSpace A)) (hc : IsClosed (W : Set (evolution.stateSpace A)))
    (h : ∀ p : bordisms.LeftFamily partitionFunction A A, ∀ hp : MinimalProjector partitionFunction traceFolds p,
      ∀ x : evolution.stateSpace A, lift K hp.1.mem x = x → x ∈ W) : W = ⊤ := by
  apply top_unique
  intro x _
  apply mem_of_minimalProjectors K traceFolds A W hc x
  exact fun p hp => h p hp _ (lift_projector_fixed K hp.1 x)

end Wormholes.TracePairingData.EuclideanEvolution
