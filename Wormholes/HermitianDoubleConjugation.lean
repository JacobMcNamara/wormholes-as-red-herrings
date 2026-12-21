module

public import Wormholes.BordismConjugationConvention

/-!
# The Hermitian identities of Appendix A with explicit double conjugation
-/

@[expose] public noncomputable section

namespace Wormholes.Bordisms

universe u v r i a h h'

open TracePairingData

variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]
  [TopologicalSpace Closed] {bordisms : Bordisms.{u,v,r} Closed Obj} {cylinders : bordisms.Cylinders}
  {ht : cylinders.Thermal} {conjugationData : Conjugation cylinders} {boundaryOps : BoundaryOps.{i}
    (cylinders.ketBordisms ht conjugationData)}
  {boundaryGeometry : boundaryOps.BoundaryGeometry.{a}}

namespace HermitianStructure

variable (hermitianData : HermitianStructure boundaryGeometry)
    (commute : ∀ A, boundaryOps.Iso (bordisms.bar (hermitianData.dual A)) (hermitianData.dual (bordisms.bar A)))
    (spin : ∀ A, hermitianData.doubleRho commute A = boundaryOps.comp (hermitianData.inverseDualCompRho A)
      (boundaryOps.twist A))

/-- The two possible comparisons differ by the central spin transformation.
This definition does not identify the spin transformation with the identity. -/
def coherent (hermitianData : HermitianStructure boundaryGeometry)
    (commute : ∀ A, boundaryOps.Iso (bordisms.bar (hermitianData.dual A)) (hermitianData.dual (bordisms.bar A)))
    (spin : ∀ A, hermitianData.doubleRho commute A = boundaryOps.comp (hermitianData.inverseDualCompRho A)
      (boundaryOps.twist A)) : HermitianConvention boundaryGeometry where
  toBordismDuality := hermitianData.toBordismDuality
  doubleConjugation := hermitianData.doubleRho commute
  rho := hermitianData.rho
  commute := commute
  rho_twice A := by
    unfold doubleRho
    rw [← boundaryGeometry.carrier.comp_assoc (hermitianData.eta
      _),boundaryGeometry.action.comp_inv,boundaryGeometry.carrier.ident_comp]
  rho_dual A := by
    rw [spin,boundaryGeometry.carrier.comp_assoc (hermitianData.inverseDualCompRho
      A),boundaryGeometry.twist_invol,boundaryGeometry.carrier.comp_ident,hermitianData.rho_dual]
  dagger := hermitianData.dagger
  ket := hermitianData.ket

/-- In particular the ordinary-swap ket comparison is unchanged. -/
theorem coherent_exchange (A : Obj) :
    (hermitianData.coherent commute spin).exchangeStructure.inverseDualCompRho A =
      hermitianData.inverseDualCompRho A := by
  change boundaryOps.comp (hermitianData.doubleRho commute A) (boundaryOps.twist A) =
    hermitianData.inverseDualCompRho A
  rw [spin,boundaryGeometry.carrier.comp_assoc,boundaryGeometry.twist_invol,boundaryGeometry.carrier.comp_ident]

end HermitianStructure

namespace BordismIdentities
variable (L : BordismIdentities boundaryGeometry)

def coherent (L : BordismIdentities boundaryGeometry)
    (commute : ∀ A, boundaryOps.Iso (bordisms.bar (L.hermitianStructure.dual A)) (L.hermitianStructure.dual
      (bordisms.bar A)))
    (spin : ∀ A, L.hermitianStructure.doubleRho commute A = boundaryOps.comp
      (L.hermitianStructure.inverseDualCompRho A) (boundaryOps.twist A)) :
    ConjugationConvention boundaryGeometry where
  hermitianStructure := L.hermitianStructure.coherent commute spin
  double A := (L.twice A).trans (spin A).symm
  conjugation := L.conjugation
  composition := L.composition
  ketLaws := L.ketLaws
  closure := L.closure
  cross := L.cross
  cylinderContractions := L.cylinderContractions

end BordismIdentities

end Wormholes.Bordisms
