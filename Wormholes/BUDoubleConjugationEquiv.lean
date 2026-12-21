module

public import Wormholes.BUDoubleConjugation

/-!
# Recovering a bounded arrow from its conjugate

A family between conjugate labels can be pulled back on conjugate
auxiliary spaces alone. Right linearity is tested on the conjugated
completed arrows, and the single-source uniqueness theorem proves that
nothing is lost on the remaining auxiliary boundaries.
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

/-- Pullback of a family on conjugate objects to the original labels. -/
def unconjugateFamily (A B : Obj) (leftFamily : bordisms.LeftFamily partitionFunction (kets.bar A)
    (kets.bar B)) :
    bordisms.LeftFamily partitionFunction A B :=
  fun X => (antiTransport (hsConjugation symmetricLaws unitorLaws partitionFunction traceFolds X A)
    (hsConjugation symmetricLaws unitorLaws partitionFunction traceFolds X B)).symm (leftFamily (kets.bar X))

theorem unconjugateFamily_apply (leftFamily : bordisms.LeftFamily partitionFunction (kets.bar A) (kets.bar B))
    (X : Obj) (x : bordisms.HSHom partitionFunction X A) :
    hsConjugation symmetricLaws unitorLaws partitionFunction traceFolds X B (unconjugateFamily symmetricLaws
      unitorLaws partitionFunction traceFolds A B leftFamily X x) =
      leftFamily (kets.bar X) (hsConjugation symmetricLaws unitorLaws partitionFunction traceFolds X A x) :=
  (hsConjugation symmetricLaws unitorLaws partitionFunction traceFolds X B).apply_symm_apply _

theorem unconjugateFamily_inBicommutant {leftFamily : bordisms.LeftFamily partitionFunction (kets.bar A)
    (kets.bar B)}
    (hv : InBicommutant partitionFunction traceFolds leftFamily) : InBicommutant partitionFunction traceFolds
      (unconjugateFamily symmetricLaws unitorLaws partitionFunction traceFolds A B leftFamily) := by
  obtain ⟨M, hM⟩ := hv.1
  refine (inBicommutant_iff partitionFunction traceFolds cylinders).mpr ⟨⟨M, fun X => ?_⟩, ?_⟩
  · rw [unconjugateFamily, LinearIsometryEquiv.norm_map]
    exact hM _
  intro X Y f x
  let T := unconjugateFamily symmetricLaws unitorLaws partitionFunction traceFolds A B leftFamily
  change T X (compose partitionFunction traceFolds X Y A x f) = compose partitionFunction traceFolds X Y B
    (T Y x) f
  apply (hsConjugation symmetricLaws unitorLaws partitionFunction traceFolds X B).injective
  dsimp only [T]
  rw [unconjugateFamily_apply, hsConjugation_comp, hsConjugation_comp,
    unconjugateFamily_apply]
  exact rightLinear_of_inBicommutant partitionFunction traceFolds hv (hsConjugation symmetricLaws unitorLaws
    partitionFunction traceFolds X Y f)
    (hsConjugation symmetricLaws unitorLaws partitionFunction traceFolds Y A x)

def unconjugateVn (A B : Obj) (V : vNHom partitionFunction traceFolds (kets.bar A) (kets.bar B)) :
    vNHom partitionFunction traceFolds A B :=
  ⟨unconjugateFamily symmetricLaws unitorLaws partitionFunction traceFolds A B V.val,
    unconjugateFamily_inBicommutant symmetricLaws unitorLaws partitionFunction traceFolds V.property⟩

theorem unconjugateVn_conjugateVn (T : vNHom partitionFunction traceFolds A B) :
    unconjugateVn symmetricLaws unitorLaws partitionFunction traceFolds A B (conjugateVn symmetricLaws
      unitorLaws partitionFunction traceFolds T) = T := by
  apply Subtype.ext
  funext X
  dsimp only [unconjugateVn, unconjugateFamily]
  rw [conjugateVn_bar, LinearIsometryEquiv.symm_apply_apply]

theorem conjugateVn_unconjugateVn (V : vNHom partitionFunction traceFolds (kets.bar A) (kets.bar B)) :
    conjugateVn symmetricLaws unitorLaws partitionFunction traceFolds (unconjugateVn symmetricLaws unitorLaws
      partitionFunction traceFolds A B V) = V := by
  symm
  apply conjugateVn_unique symmetricLaws unitorLaws partitionFunction traceFolds
  exact fun X x => (unconjugateFamily_apply symmetricLaws unitorLaws partitionFunction traceFolds V.val X x).symm

theorem conjugateVn_norm (T : vNHom partitionFunction traceFolds A B) :
    ‖conjugateVn symmetricLaws unitorLaws partitionFunction traceFolds T‖ = ‖T‖ := by
  apply le_antisymm
  · apply vN_norm_le partitionFunction traceFolds
    intro X
    rw [conjugateVn_aux, LinearIsometryEquiv.norm_map]
    exact vN_norm_apply_le partitionFunction traceFolds T _
  · apply vN_norm_le partitionFunction traceFolds
    intro X
    have h := vN_norm_apply_le partitionFunction traceFolds (conjugateVn symmetricLaws unitorLaws
      partitionFunction traceFolds T) (kets.bar X)
    rwa [conjugateVn_bar, LinearIsometryEquiv.norm_map] at h

def conjugateVnEquiv (A B : Obj) :
    vNHom partitionFunction traceFolds A B ≃ₗᵢ⋆[ℂ] vNHom partitionFunction traceFolds (kets.bar A)
      (kets.bar B) where
  toFun := conjugateVn symmetricLaws unitorLaws partitionFunction traceFolds
  invFun := unconjugateVn symmetricLaws unitorLaws partitionFunction traceFolds A B
  left_inv := unconjugateVn_conjugateVn symmetricLaws unitorLaws partitionFunction traceFolds
  right_inv := conjugateVn_unconjugateVn symmetricLaws unitorLaws partitionFunction traceFolds
  map_add' T V := by
    apply Subtype.ext
    funext X
    exact map_add (antiTransport (auxiliaryConjugation symmetricLaws unitorLaws partitionFunction traceFolds X A)
      (auxiliaryConjugation symmetricLaws unitorLaws partitionFunction traceFolds X B)) (T.val (kets.bar X))
        (V.val (kets.bar X))
  map_smul' c T := by
    apply Subtype.ext
    funext X
    exact map_smulₛₗ (antiTransport (auxiliaryConjugation symmetricLaws unitorLaws partitionFunction traceFolds
      X A)
      (auxiliaryConjugation symmetricLaws unitorLaws partitionFunction traceFolds X B)) c (T.val (kets.bar X))
  norm_map' := conjugateVn_norm symmetricLaws unitorLaws partitionFunction traceFolds

theorem conjugateVn_comp (T : vNHom partitionFunction traceFolds A B)
    (V : vNHom partitionFunction traceFolds B C) :
    conjugateVn symmetricLaws unitorLaws partitionFunction traceFolds (vNComp partitionFunction traceFolds T V) =
      vNComp partitionFunction traceFolds (conjugateVn symmetricLaws unitorLaws partitionFunction traceFolds T)
        (conjugateVn symmetricLaws unitorLaws partitionFunction traceFolds V) := by
  apply Subtype.ext
  funext X
  exact antiTransport_comp (auxiliaryConjugation symmetricLaws unitorLaws partitionFunction traceFolds X A)
    (auxiliaryConjugation symmetricLaws unitorLaws partitionFunction traceFolds X B)
      (auxiliaryConjugation symmetricLaws unitorLaws partitionFunction traceFolds X C)
    (T.val (kets.bar X)) (V.val (kets.bar X))

theorem conjugateVn_adjoint (T : vNHom partitionFunction traceFolds A B) :
    conjugateVn symmetricLaws unitorLaws partitionFunction traceFolds (vNAdjoint partitionFunction traceFolds
      T) =
      vNAdjoint partitionFunction traceFolds (conjugateVn symmetricLaws unitorLaws partitionFunction traceFolds
        T) := by
  apply Subtype.ext
  funext X
  exact antiTransport_adjoint (auxiliaryConjugation symmetricLaws unitorLaws partitionFunction traceFolds X A)
    (auxiliaryConjugation symmetricLaws unitorLaws partitionFunction traceFolds X B) (T.val (kets.bar X))

end Wormholes.TracePairingData.CBU
