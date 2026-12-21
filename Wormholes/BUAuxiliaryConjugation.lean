module

public import Wormholes.BUOverlapConjugation

/-!
# Conjugation with a relabeled auxiliary boundary

Conjugating arrows from the conjugate of X puts the double conjugate of
X at their source. The given boundary identification from X to this
double conjugate transports the source back to X. This operation commutes
with left multiplication at the other boundary.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData.CBU

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets} {X Y A B : Obj}

/-- Pull back the source of a completed bordism along a boundary identification. -/
def relabelSource (ketBoundaryIsos : boundaryOps.KetBoundaryIsos) (partitionFunction :
    PartitionFunction reflection) (e : boundaryOps.Iso X Y) (A : Obj) :
    bordisms.HSHom partitionFunction Y A ≃ₗᵢ[ℂ] bordisms.HSHom partitionFunction X A :=
  ((bordisms.dagger partitionFunction).trans (ketBoundaryIsos.postUnitary partitionFunction A e).symm).trans
    (bordisms.dagger partitionFunction)

theorem relabelSource_post_dagger (ketBoundaryIsos : boundaryOps.KetBoundaryIsos) (partitionFunction :
    PartitionFunction reflection) (e : boundaryOps.Iso X Y)
    (x : bordisms.HSHom partitionFunction Y A) :
    ketBoundaryIsos.postUnitary partitionFunction A e (bordisms.dagger partitionFunction (relabelSource
      ketBoundaryIsos partitionFunction e A x)) = bordisms.dagger partitionFunction x := by
  simp only [relabelSource, LinearIsometryEquiv.trans_apply, bordisms.dagger_invol,
    LinearIsometryEquiv.apply_symm_apply]

theorem relabelSource_ket (ketBoundaryIsos : boundaryOps.KetBoundaryIsos) (partitionFunction :
    PartitionFunction reflection) (e : boundaryOps.Iso X Y)
    (f : bordisms.Hom Y A) :
    relabelSource ketBoundaryIsos partitionFunction e A (bordisms.ket partitionFunction f) =
      bordisms.ket partitionFunction (bordisms.dag ((ketBoundaryIsos.postEquiv e).symm (bordisms.dag f))) := by
  apply (bordisms.dagger partitionFunction).injective
  apply (ketBoundaryIsos.postUnitary partitionFunction A e).injective
  rw [relabelSource_post_dagger, bordisms.dagger_ket, bordisms.dagger_ket, bordisms.invol,
    ketBoundaryIsos.postUnitary_ket]
  exact congrArg (bordisms.ket partitionFunction) ((ketBoundaryIsos.postEquiv e).apply_symm_apply
    (bordisms.dag f)).symm

theorem relabelSource_comp (ketBoundaryIsos : boundaryOps.KetBoundaryIsos) (gluing : boundaryOps.Gluing)
    (partitionFunction : PartitionFunction reflection)
    (traceFolds : bordisms.TraceFolds) (e : boundaryOps.Iso X Y) (g : bordisms.HSHom partitionFunction A B)
      (x : bordisms.HSHom partitionFunction Y A) :
    relabelSource ketBoundaryIsos partitionFunction e B (compose partitionFunction traceFolds _ _ _ g x) =
      compose partitionFunction traceFolds _ _ _ g (relabelSource ketBoundaryIsos partitionFunction e A x) := by
  apply (bordisms.dagger partitionFunction).injective
  apply (ketBoundaryIsos.postUnitary partitionFunction B e).injective
  rw [relabelSource_post_dagger, dagger_compose, dagger_compose, ketBoundaryIsos.postUnitary_compose
    partitionFunction gluing traceFolds,
    relabelSource_post_dagger]

variable (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws) (partitionFunction :
  PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)

/-- Conjugation followed by source transport along the supplied double identification. -/
def auxiliaryConjugation (X A : Obj) :
    bordisms.HSHom partitionFunction (kets.bar X) A ≃ₗᵢ⋆[ℂ] bordisms.HSHom partitionFunction X (kets.bar A) :=
  (hsConjugation symmetricLaws unitorLaws partitionFunction traceFolds (kets.bar X) A).trans (relabelSource
    symmetricLaws.ketBoundaryIsos partitionFunction (boundaryOps.double X) _)

theorem auxiliaryConjugation_ket (X : Obj) (f : bordisms.Hom (kets.bar X) A) :
    auxiliaryConjugation symmetricLaws unitorLaws partitionFunction traceFolds X A (bordisms.ket
      partitionFunction f) =
      bordisms.ket partitionFunction (bordisms.dag ((symmetricLaws.ketBoundaryIsos.postEquiv
        (boundaryOps.double X)).symm (bordisms.dag (symmetricLaws.glue.conj f)))) := by
  rw [auxiliaryConjugation, LinearIsometryEquiv.trans_apply, hsConjugation_ket,
    relabelSource_ket]

theorem auxiliaryConjugation_comp (X : Obj) (g : bordisms.HSHom partitionFunction A B)
    (x : bordisms.HSHom partitionFunction (kets.bar X) A) :
    auxiliaryConjugation symmetricLaws unitorLaws partitionFunction traceFolds X B (compose partitionFunction
      traceFolds _ _ _ g x) =
      compose partitionFunction traceFolds _ _ _ (hsConjugation symmetricLaws unitorLaws partitionFunction
        traceFolds A B g) (auxiliaryConjugation symmetricLaws unitorLaws partitionFunction traceFolds X A
        x) := by
  simp only [auxiliaryConjugation, LinearIsometryEquiv.trans_apply, hsConjugation_comp,
    relabelSource_comp symmetricLaws.ketBoundaryIsos symmetricLaws.glue partitionFunction traceFolds]

end Wormholes.TracePairingData.CBU
