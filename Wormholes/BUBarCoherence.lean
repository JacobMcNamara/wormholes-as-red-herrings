module

public import Wormholes.BUKetExchangeNaturality
public import Wormholes.BUBarRelabel
public import Wormholes.BUExchangeBoundaryIsos

/-!
# Conjugation and the identification with the double conjugate

Write d_B ∶ B → B̄̄ for the identification. On a Hilbert–Schmidt
morphism x ∶ A → B we prove that conjugating d_B ∘ x gives
d_{B̄} ∘ x̄. For bordisms, use the exchange formula twice and
cancel the change of identification on the first component.
Then extend by continuity.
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

theorem auxiliaryConjugation_overlap (A B : Obj) (x : bordisms.HSHom partitionFunction A B) :
    auxiliaryConjugation symmetricLaws unitorLaws partitionFunction traceFolds A (kets.bar B)
      (hsConjugation symmetricLaws unitorLaws partitionFunction traceFolds A B x) =
      symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction A (boundaryOps.double B) x := by
  rw [auxiliaryConjugation, LinearIsometryEquiv.trans_apply, hsConjugation_twice,
    relabelSource_doubleConjugationHS symmetricLaws partitionFunction traceFolds]

theorem ketHom_daggerConjugate (x : bordisms.HSHom partitionFunction A B) :
    kets.ketHomUnitary partitionFunction _ _ (daggerConjugate symmetricLaws unitorLaws partitionFunction
      traceFolds A B x) =
      symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction spatial.empty (exchangePair boundaryOps A B)
        (kets.ketHomUnitary partitionFunction A B x) := by
  rw [← transposeHom_eq_daggerConjugate, transposeHom_ketHomUnitary]

theorem ketHom_postUnitary (v : boundaryOps.Iso B C) (x : bordisms.HSHom partitionFunction A B) :
    kets.ketHomUnitary partitionFunction A C (symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction A
      v x) =
      symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction spatial.empty (boundaryOps.pair v
        (boundaryOps.ident (kets.bar A))) (kets.ketHomUnitary partitionFunction A B x) := by
  induction x using (bordisms.homKernel partitionFunction A B).induction_ket with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, ha]
  | hket f =>
    rw [symmetricLaws.ketBoundaryIsos.postUnitary_ket, kets.ketHomUnitary_ket, kets.ketHomUnitary_ket,
      symmetricLaws.ketBoundaryIsos.postUnitary_ket, ketBordism_post_iso symmetricLaws]

variable (boundaryGeometry : boundaryOps.BoundaryGeometry)
include boundaryGeometry

include unitorLaws traceFolds in
theorem ketHom_doubleConjugationHS_ket (f : bordisms.Hom A B) :
    kets.ketHomUnitary partitionFunction _ _ (doubleConjugationHS symmetricLaws partitionFunction A B
      (bordisms.ket partitionFunction f)) =
      bordisms.ket partitionFunction (boundaryOps.post (boundaryOps.pair (boundaryOps.double B)
        (boundaryOps.double (kets.bar A))) (kets.ketBordism A B f)) := by
  rw [← daggerConjugate_twice symmetricLaws unitorLaws partitionFunction traceFolds, ketHom_daggerConjugate,
    ketHom_daggerConjugate,
    kets.ketHomUnitary_ket, symmetricLaws.ketBoundaryIsos.postUnitary_ket,
      symmetricLaws.ketBoundaryIsos.postUnitary_ket,
    exchangePair_square boundaryGeometry]

include symmetricLaws unitorLaws traceFolds in
theorem ketHom_pre_double_ket (f : bordisms.Hom A B) :
    kets.ketHomUnitary partitionFunction _ _ (bordisms.ket partitionFunction (boundaryOps.pre
      (boundaryOps.double A) f)) =
      bordisms.ket partitionFunction (boundaryOps.post (boundaryOps.pair (boundaryOps.ident B)
        (boundaryOps.double (kets.bar A))) (kets.ketBordism A B f)) := by
  apply (symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction spatial.empty
    (boundaryOps.pair (boundaryOps.double B) (boundaryOps.ident (kets.bar (kets.bar (kets.bar A)))))).injective
  rw [← ketHom_postUnitary, ← preUnitary_ket symmetricLaws.ketBoundaryIsos,
    symmetricLaws.ketBoundaryIsos.postUnitary_ket,
    ← boundaryGeometry.action.comp, ← boundaryGeometry.carrier.pair_comp, boundaryGeometry.carrier.comp_ident,
      boundaryGeometry.carrier.ident_comp]
  exact ketHom_doubleConjugationHS_ket symmetricLaws unitorLaws partitionFunction traceFolds boundaryGeometry f

/-- Under N ↦ (N̄)† the identification of A with Ā̄ acts on the outgoing component Ā. -/
theorem daggerConjugate_pre_double_ket (f : bordisms.Hom A B) :
    daggerConjugate symmetricLaws unitorLaws partitionFunction traceFolds _ _ (bordisms.ket partitionFunction
      (boundaryOps.pre (boundaryOps.double A) f)) =
      symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction (kets.bar B) (boundaryOps.double (kets.bar A))
        (daggerConjugate symmetricLaws unitorLaws partitionFunction traceFolds A B (bordisms.ket
          partitionFunction f)) := by
  apply (kets.ketHomUnitary partitionFunction _ _).injective
  rw [ketHom_daggerConjugate, ketHom_pre_double_ket symmetricLaws unitorLaws partitionFunction traceFolds
    boundaryGeometry, symmetricLaws.ketBoundaryIsos.postUnitary_ket,
    exchangePair_second boundaryGeometry, ketHom_postUnitary, ketHom_daggerConjugate, kets.ketHomUnitary_ket,
    symmetricLaws.ketBoundaryIsos.postUnitary_ket, symmetricLaws.ketBoundaryIsos.postUnitary_ket]

theorem hsConjugation_post_double_ket (f : bordisms.Hom A B) :
    hsConjugation symmetricLaws unitorLaws partitionFunction traceFolds A _ (bordisms.ket partitionFunction
      (boundaryOps.post (boundaryOps.double B) f)) =
      symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction (kets.bar A) (boundaryOps.double (kets.bar B))
        (hsConjugation symmetricLaws unitorLaws partitionFunction traceFolds A B (bordisms.ket
          partitionFunction f)) := by
  have he := daggerConjugate_pre_double_ket symmetricLaws unitorLaws partitionFunction traceFolds
    boundaryGeometry (bordisms.dag f)
  rw [BoundaryOps.pre, bordisms.invol, ← bordisms.dagger_ket, ← bordisms.dagger_ket,
    daggerConjugate_dagger, daggerConjugate_dagger] at he
  exact he

/-- Coherence for a third conjugation. This is a theorem on the
separated overlap space, proved without a realization on QFT states. -/
theorem hsConjugation_post_double (A B : Obj) (x : bordisms.HSHom partitionFunction A B) :
    hsConjugation symmetricLaws unitorLaws partitionFunction traceFolds A (kets.bar (kets.bar B))
      (symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction A (boundaryOps.double B) x) =
      symmetricLaws.ketBoundaryIsos.postUnitary partitionFunction (kets.bar A)
        (boundaryOps.double (kets.bar B)) (hsConjugation symmetricLaws unitorLaws partitionFunction traceFolds
        A B x) := by
  induction x using (bordisms.homKernel partitionFunction A B).induction_ket with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hsmul r a ha => simp only [map_smul, map_smulₛₗ, ha]
  | hket f => rw [symmetricLaws.ketBoundaryIsos.postUnitary_ket, hsConjugation_post_double_ket symmetricLaws
      unitorLaws partitionFunction traceFolds boundaryGeometry]

end Wormholes.TracePairingData.CBU
