module

public import Wormholes.BUOverlapTransposeNaturality

/-!
# Conjugation respects † and composition in 𝒞_BU^HS

Transposition intertwines precomposition by f with postcomposition
by (f̄)†. Faithfulness of the left action gives the identities for the
images of bordisms in the Hilbert–Schmidt completion.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.CBU

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws) (partitionFunction :
    PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)
  {A B C : Obj}

include unitorLaws traceFolds

/-- Taking the adjoint of the intertwining relation shows that
conjugation commutes with † on the images of bordisms. -/
theorem conjugate_dagger_ket (f : bordisms.Hom A B) :
    bordisms.ket partitionFunction (symmetricLaws.glue.conj (bordisms.dag f)) =
      bordisms.dagger partitionFunction (bordisms.ket partitionFunction (symmetricLaws.glue.conj f)) := by
  apply left_faithful partitionFunction traceFolds cylinders
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨a, rfl⟩ := (transposeOverlap symmetricLaws partitionFunction B B).surjective x
  apply ext_inner_left ℂ
  intro y
  obtain ⟨b, rfl⟩ := (transposeOverlap symmetricLaws partitionFunction A B).surjective y
  rw [← ContinuousLinearMap.adjoint_inner_left, compose_adjoint, bordisms.dagger_ket,
    ← transposeOverlap_pre symmetricLaws unitorLaws partitionFunction traceFolds,
      LinearIsometryEquiv.inner_map_map, bordisms.dagger_ket,
    ← transposeOverlap_pre symmetricLaws unitorLaws partitionFunction traceFolds,
      LinearIsometryEquiv.inner_map_map]
  change inner ℂ ((compose partitionFunction traceFolds B A B).flip (bordisms.ket partitionFunction
    (bordisms.dag f)) b) a = _
  rw [← ContinuousLinearMap.adjoint_inner_right, flip_compose_adjoint, bordisms.dagger_ket, bordisms.invol,
    ContinuousLinearMap.flip_apply]

/-- Successive right actions give the composition law for conjugated kets. -/
theorem conjugate_comp_ket (f : bordisms.Hom B C) (g : bordisms.Hom A B) :
    bordisms.ket partitionFunction (symmetricLaws.glue.conj (bordisms.comp f g)) =
      compose partitionFunction traceFolds _ _ _ (bordisms.ket partitionFunction (symmetricLaws.glue.conj f))
        (bordisms.ket partitionFunction (symmetricLaws.glue.conj g)) := by
  apply (bordisms.dagger partitionFunction).injective
  rw [dagger_compose, bordisms.dagger_ket, bordisms.dagger_ket, bordisms.dagger_ket]
  apply left_faithful partitionFunction traceFolds cylinders
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨b, rfl⟩ := (transposeOverlap symmetricLaws partitionFunction C C).surjective x
  rw [compose_assoc, ← transposeOverlap_pre symmetricLaws unitorLaws partitionFunction
    traceFolds, ← transposeOverlap_pre symmetricLaws unitorLaws partitionFunction traceFolds,
    ← transposeOverlap_pre symmetricLaws unitorLaws partitionFunction traceFolds, compose_assoc, compose_ket]

theorem conjugate_comp_label_ket (f : bordisms.Hom B C) (g : bordisms.Hom A B) :
    bordisms.ket partitionFunction (symmetricLaws.glue.conj (bordisms.comp f g)) =
      bordisms.ket partitionFunction (bordisms.comp (symmetricLaws.glue.conj f)
        (symmetricLaws.glue.conj g)) := by
  rw [conjugate_comp_ket symmetricLaws unitorLaws partitionFunction traceFolds, compose_ket]

end Wormholes.TracePairingData.CBU
