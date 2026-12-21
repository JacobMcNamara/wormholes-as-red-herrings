module

public import Wormholes.Projectors

/-!
# Arbitrary joins of projections in 𝒞_BU^vN

For projections on A, the join acts on each ⟨⟨X | A⟩⟩ by orthogonal
projection onto the closed linear span of their ranges. The commutant
is closed under adjoints, so the family of these projections belongs
to the double commutant.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {A X Y : Obj}
  (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)

/-- The closed span of all coordinate ranges of a family of operators. -/
def projectorJoinSpace (s : Set (bordisms.LeftFamily partitionFunction A A)) (X : Obj) :
    Submodule ℂ (bordisms.HSHom partitionFunction X A) :=
  (⨆ p : s, (p.val X).range).topologicalClosure

instance projectorJoinSpace_complete (s : Set (bordisms.LeftFamily partitionFunction A A)) (X : Obj) :
    CompleteSpace (projectorJoinSpace partitionFunction s X) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- The coordinatewise orthogonal projection onto the closed span of ranges. -/
def projectorJoin (s : Set (bordisms.LeftFamily partitionFunction A A)) : bordisms.LeftFamily partitionFunction
    A A :=
  fun X => (projectorJoinSpace partitionFunction s X).starProjection

theorem range_le_projectorJoinSpace (s : Set (bordisms.LeftFamily partitionFunction A A))
    {leftFamily₁ : bordisms.LeftFamily partitionFunction A A} (hp : leftFamily₁ ∈ s) (X : Obj) :
    (leftFamily₁ X).range ≤ projectorJoinSpace partitionFunction s X :=
  (le_iSup (fun leftFamily₁ : s => (leftFamily₁.val X).range) ⟨leftFamily₁, hp⟩).trans
    (Submodule.le_topologicalClosure _)

/-- Every morphism in the commutant preserves the closed span defining the join. -/
theorem projectorJoinSpace_invariant (s : Set (bordisms.LeftFamily partitionFunction A A))
    (hs : ∀ p ∈ s, IsProjector partitionFunction traceFolds p)
    (rightFamily : bordisms.RightFamily partitionFunction X Y) (hU : InCommutant partitionFunction traceFolds
      rightFamily)
    {x : bordisms.HSHom partitionFunction Y A} (hx : x ∈ projectorJoinSpace partitionFunction s Y) :
    rightFamily A x ∈ projectorJoinSpace partitionFunction s X := by
  have hle : projectorJoinSpace partitionFunction s Y ≤
      (projectorJoinSpace partitionFunction s X).comap (rightFamily A).toLinearMap := by
    apply Submodule.topologicalClosure_minimal
    · refine iSup_le fun p => ?_
      rintro y ⟨x, rfl⟩
      change rightFamily A (p.val Y x) ∈ projectorJoinSpace partitionFunction s X
      rw [← (hs p.val p.property).mem.2 rightFamily hU x]
      exact range_le_projectorJoinSpace partitionFunction s p.property X ⟨rightFamily A x, rfl⟩
    · exact (Submodule.isClosed_topologicalClosure _).preimage (rightFamily A).continuous
  exact hle hx

/-- The coordinatewise projection is uniformly contractive and commutes with
every prime-commutant arrow. -/
theorem projectorJoin_isProjector (s : Set (bordisms.LeftFamily partitionFunction A A))
    (hs : ∀ p ∈ s, IsProjector partitionFunction traceFolds p) :
    IsProjector partitionFunction traceFolds (projectorJoin partitionFunction s) := by
  constructor
  · refine ⟨⟨1, fun X => (projectorJoinSpace partitionFunction s X).starProjection_norm_le⟩, ?_⟩
    intro X Y U hU x
    change (projectorJoinSpace partitionFunction s X).starProjection (U A x) =
      U A ((projectorJoinSpace partitionFunction s Y).starProjection x)
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · exact projectorJoinSpace_invariant partitionFunction traceFolds s hs U hU
        (Submodule.starProjection_apply_mem _ x)
    · intro y hy
      rw [← map_sub, ← (U A).adjoint_inner_right]
      apply Submodule.starProjection_inner_eq_zero
      exact projectorJoinSpace_invariant partitionFunction traceFolds s hs (rightFamilyAdjoint
        partitionFunction U)
        (inCommutant_adjoint partitionFunction traceFolds hU) hy
  · intro X x
    exact Submodule.starProjection_eq_self_iff.mpr
      (Submodule.starProjection_apply_mem _ x)
  · intro X
    exact (isSelfAdjoint_starProjection (projectorJoinSpace partitionFunction s X)).adjoint_eq

theorem under_projectorJoin (s : Set (bordisms.LeftFamily partitionFunction A A))
    {leftFamily₁ : bordisms.LeftFamily partitionFunction A A} (hp : leftFamily₁ ∈ s) :
    Under leftFamily₁ (projectorJoin partitionFunction s) := by
  intro X x
  exact Submodule.starProjection_eq_self_iff.mpr
    (range_le_projectorJoinSpace partitionFunction s hp X ⟨x, rfl⟩)

/-- Any operator fixing every range also fixes the range of the join. -/
theorem projectorJoin_under (s : Set (bordisms.LeftFamily partitionFunction A A))
    {leftFamily₂ : bordisms.LeftFamily partitionFunction A A} (hr : ∀ p ∈ s, Under p leftFamily₂) :
    Under (projectorJoin partitionFunction s) leftFamily₂ := by
  intro X x
  have hle : projectorJoinSpace partitionFunction s X ≤
      (leftFamily₂ X - ContinuousLinearMap.id ℂ (bordisms.HSHom partitionFunction X A)).ker := by
    apply Submodule.topologicalClosure_minimal
    · refine iSup_le fun p => ?_
      rintro y ⟨z, rfl⟩
      change leftFamily₂ X (p.val X z) - p.val X z = 0
      exact sub_eq_zero.mpr (hr p.val p.property X z)
    · exact ContinuousLinearMap.isClosed_ker _
  have hmem := hle (Submodule.starProjection_apply_mem (projectorJoinSpace partitionFunction s X) x)
  exact sub_eq_zero.mp hmem

/-- Arbitrary sets of orthogonal projections have a join inside the uniformly
bounded regular double commutant. -/
theorem exists_projector_join (s : Set (bordisms.LeftFamily partitionFunction A A))
    (hs : ∀ p ∈ s, IsProjector partitionFunction traceFolds p) :
    ∃ q, IsProjector partitionFunction traceFolds q ∧ (∀ p ∈ s, Under p q) ∧
      ∀ r, IsProjector partitionFunction traceFolds r → (∀ p ∈ s, Under p r) → Under q r := by
  refine ⟨projectorJoin partitionFunction s, projectorJoin_isProjector partitionFunction traceFolds s hs,
    fun _ hp => under_projectorJoin partitionFunction s hp, ?_⟩
  intro r _ hr
  exact projectorJoin_under partitionFunction s hr

end Wormholes.TracePairingData
