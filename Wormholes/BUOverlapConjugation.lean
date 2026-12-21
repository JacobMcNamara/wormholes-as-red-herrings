module

public import Wormholes.BUConjugateGram
public import Wormholes.BUConjugateDensity

/-!
# Conjugation on 𝒞_BU^HS(A → B)

On bordisms N ↦ (N̄)† preserves the trace pairing and has
dense image after taking the linear span. Thus it extends to
a unitary 𝒞_BU^HS(A → B) → 𝒞_BU^HS(B̄ → Ā). Composing with
the adjoint gives the antiunitary extension of N ↦ N̄.
-/

@[expose] public noncomputable section

open CategoryTheory Filter
open scoped Topology

namespace Wormholes.TracePairingData.CBU

open BoundaryOps BoundaryOps.SymmetricLaws

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {spatial : bordisms.SpatialData} {disjointUnion : bordisms.TensorData} {cylinders : bordisms.CylinderSemigroup}
  {kets : KetBordisms spatial disjointUnion cylinders} {boundaryOps : BoundaryOps kets}
  (symmetricLaws : boundaryOps.SymmetricLaws) (unitorLaws : boundaryOps.UnitorLaws) (partitionFunction :
    PartitionFunction reflection) (traceFolds : bordisms.TraceFolds)
  {A B C : Obj}

/-- The unitary extension of N ↦ (N̄)†. -/
def daggerConjugate (A B : Obj) :
    bordisms.HSHom partitionFunction A B ≃ₗᵢ[ℂ] bordisms.HSHom partitionFunction (kets.bar B) (kets.bar A) :=
  ((existsUnique_minimalRealizationEquiv (fun f : bordisms.Hom A B => bordisms.ket partitionFunction f)
    (fun f : bordisms.Hom A B => bordisms.ket partitionFunction (bordisms.dag (symmetricLaws.glue.conj f)))
    (bordisms.homKernel partitionFunction A B).closure_span_ket (daggerConjugate_dense symmetricLaws unitorLaws
      partitionFunction traceFolds A B)
    (fun f g => (daggerConjugate_inner symmetricLaws unitorLaws partitionFunction traceFolds f
      g).symm)).exists).choose

theorem daggerConjugate_ket (f : bordisms.Hom A B) :
    daggerConjugate symmetricLaws unitorLaws partitionFunction traceFolds A B (bordisms.ket partitionFunction
      f) = bordisms.ket partitionFunction (bordisms.dag (symmetricLaws.glue.conj f)) :=
  ((existsUnique_minimalRealizationEquiv (fun g : bordisms.Hom A B => bordisms.ket partitionFunction g)
    (fun g : bordisms.Hom A B => bordisms.ket partitionFunction (bordisms.dag (symmetricLaws.glue.conj g)))
    (bordisms.homKernel partitionFunction A B).closure_span_ket (daggerConjugate_dense symmetricLaws unitorLaws
      partitionFunction traceFolds A B)
    (fun g k => (daggerConjugate_inner symmetricLaws unitorLaws partitionFunction traceFolds g
      k).symm)).exists).choose_spec f

/-- Recover the preexisting endomorphism transpose. -/
theorem daggerConjugate_end (A : Obj) :
    daggerConjugate symmetricLaws unitorLaws partitionFunction traceFolds A A =
      symmetricLaws.ketBoundaryIsos.transposeEnd partitionFunction A := by
  apply LinearIsometryEquiv.ext
  intro x
  induction x using (bordisms.homKernel partitionFunction A A).induction_ket with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hsmul c x hx => rw [map_smul, map_smul, hx]
  | hket f =>
    rw [daggerConjugate_ket, symmetricLaws.ketBoundaryIsos.transposeEnd_ket partitionFunction symmetricLaws.glue,
      conjugate_dagger_ket symmetricLaws unitorLaws partitionFunction traceFolds, bordisms.dagger_ket]

theorem daggerConjugate_comp (x : bordisms.HSHom partitionFunction B C)
    (y : bordisms.HSHom partitionFunction A B) :
    daggerConjugate symmetricLaws unitorLaws partitionFunction traceFolds A C (compose partitionFunction
      traceFolds A B C x y) =
      compose partitionFunction traceFolds _ _ _ (daggerConjugate symmetricLaws unitorLaws partitionFunction
        traceFolds A B y)
        (daggerConjugate symmetricLaws unitorLaws partitionFunction traceFolds B C x) := by
  induction x using (bordisms.homKernel partitionFunction B C).induction_ket with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp
  | hadd a b ha hb => simp only [map_add, add_apply, ha, hb]
  | hsmul c a ha => simp only [map_smul, smul_apply, ha]
  | hket f =>
    induction y using (bordisms.homKernel partitionFunction A B).induction_ket with
    | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | hzero => simp
    | hadd a b ha hb => simp only [map_add, add_apply, ha, hb]
    | hsmul c a ha => simp only [map_smul, smul_apply, ha]
    | hket g =>
      rw [compose_ket, daggerConjugate_ket, ← bordisms.dagger_ket,
        conjugate_comp_ket symmetricLaws unitorLaws partitionFunction traceFolds, dagger_compose,
          bordisms.dagger_ket, bordisms.dagger_ket,
        daggerConjugate_ket, daggerConjugate_ket]

theorem daggerConjugate_dagger (x : bordisms.HSHom partitionFunction A B) :
    daggerConjugate symmetricLaws unitorLaws partitionFunction traceFolds B A (bordisms.dagger
      partitionFunction x) =
      bordisms.dagger partitionFunction (daggerConjugate symmetricLaws unitorLaws partitionFunction traceFolds
        A B x) := by
  induction x using (bordisms.homKernel partitionFunction A B).induction_ket with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul c a ha => simp only [map_smul, map_smulₛₗ, ha]
  | hket f =>
    rw [bordisms.dagger_ket, daggerConjugate_ket, ← bordisms.dagger_ket, conjugate_dagger_ket symmetricLaws
      unitorLaws partitionFunction traceFolds,
      daggerConjugate_ket, bordisms.dagger_ket]

/-- Conjugation 𝒞_BU^HS(A → B) → 𝒞_BU^HS(Ā → B̄). -/
def hsConjugation (A B : Obj) :
    bordisms.HSHom partitionFunction A B ≃ₗᵢ⋆[ℂ] bordisms.HSHom partitionFunction (kets.bar A) (kets.bar B) :=
  (daggerConjugate symmetricLaws unitorLaws partitionFunction traceFolds A B).trans (bordisms.dagger
    partitionFunction)

theorem hsConjugation_ket (f : bordisms.Hom A B) :
    hsConjugation symmetricLaws unitorLaws partitionFunction traceFolds A B (bordisms.ket partitionFunction
      f) = bordisms.ket partitionFunction (symmetricLaws.glue.conj f) := by
  rw [hsConjugation, LinearIsometryEquiv.trans_apply, daggerConjugate_ket,
    bordisms.dagger_ket, bordisms.invol]

theorem hsConjugation_comp (x : bordisms.HSHom partitionFunction B C) (y : bordisms.HSHom partitionFunction
    A B) :
    hsConjugation symmetricLaws unitorLaws partitionFunction traceFolds A C (compose partitionFunction
      traceFolds _ _ _ x y) =
      compose partitionFunction traceFolds _ _ _ (hsConjugation symmetricLaws unitorLaws partitionFunction
        traceFolds B C x)
        (hsConjugation symmetricLaws unitorLaws partitionFunction traceFolds A B y) := by
  simp only [hsConjugation, LinearIsometryEquiv.trans_apply, daggerConjugate_comp,
    dagger_compose]

theorem hsConjugation_dagger (x : bordisms.HSHom partitionFunction A B) :
    hsConjugation symmetricLaws unitorLaws partitionFunction traceFolds B A (bordisms.dagger partitionFunction
      x) =
      bordisms.dagger partitionFunction (hsConjugation symmetricLaws unitorLaws partitionFunction traceFolds
        A B x) := by
  simp only [hsConjugation, LinearIsometryEquiv.trans_apply, daggerConjugate_dagger]

end Wormholes.TracePairingData.CBU
