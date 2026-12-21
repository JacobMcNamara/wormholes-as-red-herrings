module

public import Wormholes.Atomicity
public import Wormholes.ProjectorSum
public import Wormholes.TensorMultipliers

/-!
# Testing membership in a closed subspace using minimal projectors

For x in the Hilbert space of morphisms X → A ⊔ B, suppose that
(p ⊔ q)x lies in the subspace for each pair of minimal projectors on
A and B. Apply partial duality on one factor at a time and sum the
two resolutions of the identity successively to conclude that x
lies in the subspace.
-/

@[expose] public noncomputable section

open scoped Classical

namespace Wormholes.TracePairingData.TensorData.PartialComposition

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} {disjointUnion :
    bordisms.TensorData}
  (partialComposition : disjointUnion.PartialComposition) (partitionFunction : PartitionFunction reflection)
    (traceFolds : bordisms.TraceFolds) (cylinders : bordisms.CylinderSemigroup)

include cylinders

private theorem sum_minimalProjectors (A : Obj) :
    ∃ s : Set (bordisms.LeftFamily partitionFunction A A), (∀ p ∈ s, MinimalProjector partitionFunction
      traceFolds p) ∧
      ∀ (X : Obj) (y : bordisms.HSHom partitionFunction X A), HasSum (fun p : s => p.val X y) y := by
  let leftFamily₁ : bordisms.LeftFamily partitionFunction A A := fun X => ContinuousLinearMap.id ℂ
    (bordisms.HSHom partitionFunction X A)
  have he : IsProjector partitionFunction traceFolds leftFamily₁ :=
    ⟨inBicommutant_id partitionFunction traceFolds A, fun _ _ => rfl, fun _ => ContinuousLinearMap.adjoint_id⟩
  obtain ⟨s, horth, hs, hleast⟩ := atomicity partitionFunction traceFolds cylinders he
  have hproj : ∀ p ∈ s, IsProjector partitionFunction traceFolds p := fun p hp => (hs p hp).1.1
  have hjoin : Under leftFamily₁ (projectorJoin partitionFunction s) :=
    hleast _ (projectorJoin_isProjector partitionFunction traceFolds s hproj)
      (fun _ hp => under_projectorJoin partitionFunction s hp)
  refine ⟨s, fun p hp => (hs p hp).1, ?_⟩
  intro X y
  have hj : projectorJoin partitionFunction s X y = y := hjoin X y
  simpa only [hj] using hasSum_projectorJoin partitionFunction traceFolds s hproj horth X y

/-- A closed subspace contains a vector whenever it contains every
component obtained by acting with minimal projections on both legs. -/
theorem product_dense_of_sectors (A B X : Obj)
    (V : Submodule ℂ (bordisms.HSHom partitionFunction X (disjointUnion.obj A B)))
    (hc : IsClosed (V : Set (bordisms.HSHom partitionFunction X (disjointUnion.obj A B))))
    (x : bordisms.HSHom partitionFunction X (disjointUnion.obj A B))
    (h : ∀ p : bordisms.LeftFamily partitionFunction A A, MinimalProjector partitionFunction traceFolds p →
      ∀ leftFamily₂ : bordisms.LeftFamily partitionFunction B B, MinimalProjector partitionFunction traceFolds
        leftFamily₂ → partialComposition.product partitionFunction p leftFamily₂ X x ∈ V) :
    x ∈ V := by
  obtain ⟨s, hs, hsum⟩ := sum_minimalProjectors partitionFunction traceFolds cylinders A
  obtain ⟨t, ht, hsum'⟩ := sum_minimalProjectors partitionFunction traceFolds cylinders B
  have hleft (y : bordisms.HSHom partitionFunction X (disjointUnion.obj A B)) :
      HasSum (fun p : s => partialComposition.legL partitionFunction p.val B X y) y := by
    have hmap := (partialComposition.rightOutputUnitary partitionFunction X A
      B).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasSum
      (hsum (partialComposition.inputWithRightDual X B) (partialComposition.rightOutputUnitary
        partitionFunction X A B y))
    simpa only [legL_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.symm_apply_apply] using hmap
  have hright : HasSum (fun leftFamily₂ : t => partialComposition.legR partitionFunction leftFamily₂.val A
    X x) x := by
    have hmap := (partialComposition.leftOutputUnitary partitionFunction X A
      B).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasSum
      (hsum' (partialComposition.inputWithLeftDual X A) (partialComposition.leftOutputUnitary partitionFunction
        X A B x))
    simpa only [legR_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.symm_apply_apply] using hmap
  apply HasSum.mem hc (fun leftFamily₂ : t => ?_) hright
  apply HasSum.mem hc (fun p : s => ?_) (hleft (partialComposition.legR partitionFunction leftFamily₂.val A X x))
  exact h p.val (hs p.val p.property) leftFamily₂.val (ht leftFamily₂.val leftFamily₂.property)

end Wormholes.TracePairingData.TensorData.PartialComposition
