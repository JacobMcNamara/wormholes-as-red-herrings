module

public import Wormholes.BUDisjointIsometry
public import Wormholes.BoundaryOperators
public import Wormholes.FrontNaturality

/-!
# Transport of surjectivity for disjoint preparations

Relabeling the second boundary takes disjoint preparation kets to disjoint
preparation kets. The transported image is closed, so it contains the
entire target whenever disjoint preparations exhaust the relabeled target.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.BoundaryOps

private theorem surjective_of_tensorKet_mem {I J H V : Type*}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (K : PositiveKernel I) (L : PositiveKernel J)
    (f : H →ₗᵢ[ℂ] V) (g : TensorHilbert K L →ₗᵢ[ℂ] V) (hg : Function.Surjective g)
    (h : ∀ i j, g (tensorKet K L (i, j)) ∈ f.toLinearMap.range) :
    Function.Surjective f := by
  have hspan : Submodule.span ℂ (Set.range (tensorKet K L)) ≤
      f.toLinearMap.range.comap g.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact h i j
  have hc : IsClosed (f.toLinearMap.range : Set V) :=
    f.isometry.isClosedEmbedding.isClosed_range
  have hall := (Submodule.span ℂ (Set.range (tensorKet K L))).topologicalClosure_minimal
    hspan (hc.preimage g.continuous)
  rw [closure_span_tensorKet] at hall
  intro v
  obtain ⟨x, rfl⟩ := hg v
  exact hall (Submodule.mem_top : x ∈ (⊤ : Submodule ℂ (TensorHilbert K L)))

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets} {B C E : Obj}

/-- Boundary relabeling on the Hilbert spaces of fillings. -/
def postFillingUnitary (ketBoundaryIsos : boundaryOps.KetBoundaryIsos) (partitionFunction :
    PartitionFunction reflection) (u : boundaryOps.Iso C E) :
    (partitionFunction.kernel C).Hilbert ≃ₗᵢ[ℂ] (partitionFunction.kernel E).Hilbert :=
  (spatial.preparationUnitary partitionFunction C).symm.trans
    ((ketBoundaryIsos.postUnitary partitionFunction spatial.empty u).trans (spatial.preparationUnitary
      partitionFunction E))

theorem postFillingUnitary_ket (ketBoundaryIsos : boundaryOps.KetBoundaryIsos) (partitionFunction :
    PartitionFunction reflection)
    (u : boundaryOps.Iso C E) (M : reflection.Filling C) :
    postFillingUnitary ketBoundaryIsos partitionFunction u ((partitionFunction.kernel C).ket M) =
      (partitionFunction.kernel E).ket (spatial.prepare E (boundaryOps.post u ((spatial.prepare C).symm
        M))) := by
  rw [postFillingUnitary, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    spatial.preparationUnitary_symm_ket, ketBoundaryIsos.postUnitary_ket, spatial.preparationUnitary_ket]

theorem pairPreparation_post_right (gluing : boundaryOps.Gluing) (postLaws : boundaryOps.PostLaws)
    (u : boundaryOps.Iso C E) (x : bordisms.Hom spatial.empty B) (y : bordisms.Hom spatial.empty C) :
    boundaryOps.post (boundaryOps.pair (boundaryOps.ident B) u) (pairPreparation boundaryOps x y) =
      pairPreparation boundaryOps x (boundaryOps.post u y) := by
  rw [pairPreparation, ← gluing.post_comp, postLaws.pair, postLaws.ident, pairPreparation]

/-- Surjectivity of the disjoint preparation isometry survives replacing
its second boundary by an isomorphic boundary. -/
theorem disjointIsometry_surjective_of_iso (gluing : boundaryOps.Gluing) (ketBoundaryIsos :
    boundaryOps.KetBoundaryIsos)
    (postLaws : boundaryOps.PostLaws) (partitionFunction : PartitionFunction reflection) (B : Obj) {C E : Obj}
      (u : boundaryOps.Iso C E)
    (h : Function.Surjective (disjointIsometry gluing ketBoundaryIsos partitionFunction B E)) :
    Function.Surjective (disjointIsometry gluing ketBoundaryIsos partitionFunction B C) := by
  let e := postFillingUnitary ketBoundaryIsos partitionFunction (boundaryOps.pair (boundaryOps.ident B) u)
  have hu : Function.Surjective (e.toLinearIsometry.comp (disjointIsometry gluing ketBoundaryIsos
    partitionFunction B C)) := by
    apply surjective_of_tensorKet_mem (partitionFunction.kernel B) (partitionFunction.kernel E) _
      (disjointIsometry gluing ketBoundaryIsos partitionFunction B E) h
    intro M N
    obtain ⟨y, hy⟩ := (ketBoundaryIsos.post_equiv u).surjective ((spatial.prepare E).symm N)
    refine ⟨HilbertTensor.pure ((partitionFunction.kernel B).ket M) ((partitionFunction.kernel C).ket
      (spatial.prepare C y)), ?_⟩
    change e (disjointIsometry gluing ketBoundaryIsos partitionFunction B C (HilbertTensor.pure _ _)) =
      disjointIsometry gluing ketBoundaryIsos partitionFunction B E (HilbertTensor.pure
        ((partitionFunction.kernel B).ket M) ((partitionFunction.kernel E).ket N))
    rw [disjointIsometry_ket, disjointIsometry_ket, postFillingUnitary_ket,
      disjointFilling, disjointFilling, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      pairPreparation_post_right gluing postLaws, hy]
  intro z
  obtain ⟨t, ht⟩ := hu (e z)
  exact ⟨t, e.injective ht⟩

end Wormholes.TracePairingData.BoundaryOps
