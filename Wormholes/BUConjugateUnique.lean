module

public import Wormholes.BUOverlapConjugation

/-!
# Uniqueness of conjugation on the Hilbert space of morphisms

The action on the kets of bordisms determines the antiunitary by
conjugate linearity and density of their complex span.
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
  {A B : Obj}

theorem hsConjugation_unique
    (V : bordisms.HSHom partitionFunction A B ≃ₗᵢ⋆[ℂ] bordisms.HSHom partitionFunction (kets.bar A) (kets.bar B))
    (h : ∀ f : bordisms.Hom A B, V (bordisms.ket partitionFunction f) = bordisms.ket partitionFunction
      (symmetricLaws.glue.conj f)) :
    V = hsConjugation symmetricLaws unitorLaws partitionFunction traceFolds A B := by
  apply LinearIsometryEquiv.ext
  intro x
  induction x using (bordisms.homKernel partitionFunction A B).induction_ket with
  | hclosed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | hzero => simp
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hsmul c x hx => rw [map_smulₛₗ, map_smulₛₗ, hx]
  | hket f => exact (h f).trans (hsConjugation_ket symmetricLaws unitorLaws partitionFunction traceFolds f).symm

/-- The supplied conjugation on geometric kets determines the operator,
even when the auxiliary laws and diagrams used in the proofs differ. -/
theorem hsConjugation_eq {boundaryOps' : BoundaryOps kets} (H' : boundaryOps'.SymmetricLaws)
    (u' : boundaryOps'.UnitorLaws) (traceFolds' : bordisms.TraceFolds)
    (h : ∀ f : bordisms.Hom A B, bordisms.ket partitionFunction (symmetricLaws.glue.conj f) =
      bordisms.ket partitionFunction (H'.glue.conj f)) :
    hsConjugation symmetricLaws unitorLaws partitionFunction traceFolds A B =
      hsConjugation H' u' partitionFunction traceFolds' A B :=
  hsConjugation_unique H' u' partitionFunction traceFolds' _ fun f =>
    (hsConjugation_ket symmetricLaws unitorLaws partitionFunction traceFolds f).trans (h f)

end Wormholes.TracePairingData.CBU
