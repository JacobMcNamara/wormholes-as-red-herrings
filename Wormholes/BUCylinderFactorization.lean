module

public import Wormholes.BUDisjointComparison
public import Wormholes.BUOneCylinder

/-!
# Factorization from a single cylinder

The image of composition through ∅ is closed under limits and
postcomposition. For s > 0 right multiplication by C_A(s) is injective
and self-adjoint, hence has dense range. Thus the cylinder ket lies
in this image precisely when the image is all of ⟨⟨A | A⟩⟩.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.CBU

open BoundaryOps

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection} (spatial :
    bordisms.SpatialData)
  (partitionFunction : PartitionFunction reflection) (traceFolds : bordisms.TraceFolds) {A B C : Obj}

/-- Postcomposition preserves the image of composition through ∅. -/
theorem compose_mem_throughEmpty (x : bordisms.HSHom partitionFunction B C)
    {y : bordisms.HSHom partitionFunction A B}
    (hy : y ∈ Set.range (throughEmpty spatial partitionFunction traceFolds A B)) :
    compose partitionFunction traceFolds A B C x y ∈ Set.range (throughEmpty spatial partitionFunction
      traceFolds A C) := by
  let V := throughEmpty spatial partitionFunction traceFolds A C
  let T := compose partitionFunction traceFolds A B C x
  have h : (throughEmpty spatial partitionFunction traceFolds A B).toLinearMap.range ≤
      V.toLinearMap.range.comap T.toLinearMap := by
    rw [HilbertTensor.range_eq_closedSpan]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (V.isometry.isClosedEmbedding.isClosed_range.preimage T.continuous)
    rintro _ ⟨u, v, rfl⟩
    refine ⟨HilbertTensor.pure (compose partitionFunction traceFolds spatial.empty B C x u) v, ?_⟩
    change throughEmpty spatial partitionFunction traceFolds A C _ =
      compose partitionFunction traceFolds A B C x (throughEmpty spatial partitionFunction traceFolds A B
        (HilbertTensor.pure u v))
    rw [throughEmpty_pure, throughEmpty_pure, compose_assoc]
  exact h hy

variable (cylinders : bordisms.CylinderSemigroup)

/-- The right translates of this one positive cylinder are dense. -/
theorem right_cylinder_dense (A B : Obj) {s : ℝ} (hs : 0 < s) :
    Dense (Set.range (right partitionFunction traceFolds B (cylinders.cyl A s))) := by
  let T := right partitionFunction traceFolds B (cylinders.cyl A s)
  have hk : T.ker = ⊥ := LinearMap.ker_eq_bot.mpr (right_cylinder_injective partitionFunction traceFolds
    cylinders A B s hs)
  have ha : T.adjoint = T := by
    unfold T
    rw [right_adjoint, cylinders.self A s hs]
  change Dense (T.range : Set (bordisms.HSHom partitionFunction A B))
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_orthogonal_eq_closure,
    ContinuousLinearMap.orthogonal_range, ha, hk, Submodule.bot_orthogonal_eq_top]

theorem cylinder_mem_throughEmpty_iff (A : Obj) {s : ℝ} (hs : 0 < s) :
    bordisms.ket partitionFunction (cylinders.cyl A s) ∈ Set.range (throughEmpty spatial partitionFunction
      traceFolds A A) ↔
      Function.Surjective (throughEmpty spatial partitionFunction traceFolds A A) := by
  refine ⟨fun h => ?_, fun h => h _⟩
  have hr : Set.range (right partitionFunction traceFolds A (cylinders.cyl A s)) ⊆ Set.range (throughEmpty
    spatial partitionFunction traceFolds A A) := by
    rintro _ ⟨x,rfl⟩
    exact compose_mem_throughEmpty spatial partitionFunction traceFolds x h
  intro y
  exact closure_minimal hr (throughEmpty spatial partitionFunction traceFolds A
    A).isometry.isClosedEmbedding.isClosed_range
    (right_cylinder_dense partitionFunction traceFolds cylinders A A hs y)

variable {spatial cylinders} {disjointUnion : bordisms.TensorData} {kets : KetBordisms spatial disjointUnion
  cylinders} {boundaryOps : BoundaryOps kets}
  (gluing : boundaryOps.Gluing) (ketBoundaryIsos : boundaryOps.KetBoundaryIsos) (unitorLaws :
    boundaryOps.UnitorLaws)

include unitorLaws in
theorem disjoint_surjective_iff_throughEmpty (A B : Obj) :
    Function.Surjective (disjointIsometry gluing ketBoundaryIsos partitionFunction B (kets.bar A)) ↔
      Function.Surjective (throughEmpty spatial partitionFunction traceFolds A B) := by
  have he : Function.Surjective (disjointIsometry gluing ketBoundaryIsos partitionFunction B (kets.bar A)) ↔
      Function.Surjective ((universalKetUnitary kets partitionFunction A B).toLinearIsometry.comp
        (throughEmpty spatial partitionFunction traceFolds A B)) := by
    change Function.Surjective (disjointIsometry gluing ketBoundaryIsos partitionFunction B
      (kets.bar A)).toLinearMap ↔
      Function.Surjective ((universalKetUnitary kets partitionFunction A B).toLinearIsometry.comp
        (throughEmpty spatial partitionFunction traceFolds A B)).toLinearMap
    rw [← LinearMap.range_eq_top, ← LinearMap.range_eq_top, disjointIsometry_range gluing ketBoundaryIsos
      unitorLaws partitionFunction traceFolds]
  rw [he]
  constructor
  · intro h z
    obtain ⟨t, ht⟩ := h (universalKetUnitary kets partitionFunction A B z)
    exact ⟨t, (universalKetUnitary kets partitionFunction A B).injective ht⟩
  · intro h
    exact (universalKetUnitary kets partitionFunction A B).surjective.comp h

include unitorLaws in
theorem cylinder_factorization_iff (A : Obj) {s : ℝ} (hs : 0 < s) :
    bordisms.ket partitionFunction (cylinders.cyl A s) ∈ Set.range (throughEmpty spatial partitionFunction
      traceFolds A A) ↔
      Function.Surjective (disjointIsometry gluing ketBoundaryIsos partitionFunction A (kets.bar A)) := by
  rw [cylinder_mem_throughEmpty_iff spatial partitionFunction traceFolds cylinders A hs,
    disjoint_surjective_iff_throughEmpty partitionFunction traceFolds gluing ketBoundaryIsos unitorLaws]

end Wormholes.TracePairingData.CBU
