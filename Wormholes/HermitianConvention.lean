module

public import Wormholes.BordismIdentities

/-!
# The identities for ρ with explicit double duals

This auxiliary formulation allows a specified identification of
A with Ā̄, for instance in the signed interval examples. In the Pin⁺
convention for 𝓧-manifolds the equations reduce to
ρ_{Ā^∨} ∘ ρ_A = id_A and (ρ_{Ā}^∨)⁻¹ ∘ ρ_A = θ_A.
The latter gives the twist in the exchange of ket outputs.
-/

@[expose] public noncomputable section

namespace Wormholes.Bordisms

universe u v r i a h h'

open TracePairingData

variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]
  [TopologicalSpace Closed] {bordisms : Bordisms.{u,v,r} Closed Obj} {cylinders : bordisms.Cylinders}
  {ht : cylinders.Thermal} {conjugation : Conjugation cylinders} {boundaryOps : BoundaryOps.{i}
    (cylinders.ketBordisms ht conjugation)}
  {boundaryGeometry : boundaryOps.BoundaryGeometry.{a}}

/-- The map `doubleConjugation` here implements the identification of A with Ā̄.
The equation `rho_twice` uses ρ_{Ā^∨} and `rho_dual` uses
(ρ_{Ā}^∨)⁻¹. The latter includes the twist θ_A. -/
structure HermitianConvention (boundaryGeometry : boundaryOps.BoundaryGeometry.{a}) extends BordismDuality
    boundaryOps where
  doubleConjugation : ∀ A, boundaryOps.Iso A (bordisms.bar (bordisms.bar A))
  rho : ∀ A, boundaryOps.Iso A (dual (bordisms.bar A))
  commute : ∀ A, boundaryOps.Iso (bordisms.bar (dual A)) (dual (bordisms.bar A))
  rho_twice : ∀ A, boundaryOps.comp (inverseDualIso (commute (bordisms.bar A)))
      (boundaryOps.comp (rho (dual (bordisms.bar A))) (rho A)) =
    boundaryOps.comp (eta (bordisms.bar (bordisms.bar A))) (doubleConjugation A)
  rho_dual : ∀ A, boundaryOps.comp (inverseDualIso (rho (bordisms.bar A))) (rho A) =
    boundaryOps.comp (eta (bordisms.bar (bordisms.bar A))) (boundaryOps.comp (doubleConjugation A)
      (boundaryOps.twist A))
  dagger : ∀ {A C} (f : bordisms.Hom A C), bordisms.dag f =
    boundaryOps.post (boundaryGeometry.action.inv (rho A)) (boundaryOps.pre (boundaryGeometry.action.inv
      (rho C)) (dualHom (conjugation.conj f)))
  ket : ∀ {A C} (f : bordisms.Hom A C), bordisms.ketBordism A C f =
    boundaryOps.post (boundaryOps.pair (boundaryOps.ident C) (boundaryGeometry.action.inv (eta
      (bordisms.bar A))))
      (dualizeInput (dual (bordisms.bar A)) C (boundaryOps.pre (rho A) f))

namespace HermitianConvention

variable (M : HermitianConvention boundaryGeometry)

/-- For the exchange of ket outputs, include θ_A in the map
to the double conjugate. This implements (A.32) with the Pin⁺ correction. -/
def exchangeStructure : HermitianStructure boundaryGeometry where
  toBordismDuality := M.toBordismDuality
  inverseDualCompRho A := boundaryOps.comp (M.doubleConjugation A) (boundaryOps.twist A)
  rho := M.rho
  rho_dual := M.rho_dual
  dagger := M.dagger
  ket := M.ket

theorem doubleRho_eq_doubleConjugation (A : Obj) : M.exchangeStructure.doubleRho M.commute A =
    M.doubleConjugation A := by
  unfold HermitianStructure.doubleRho
  change boundaryOps.comp (boundaryGeometry.action.inv (M.eta (bordisms.bar (bordisms.bar A))))
    (boundaryOps.comp (M.inverseDualIso (M.commute (bordisms.bar A)))
      (boundaryOps.comp (M.rho (M.dual (bordisms.bar A))) (M.rho A))) = M.doubleConjugation A
  rw [M.rho_twice,← boundaryGeometry.carrier.comp_assoc,boundaryGeometry.action.inv_comp,boundaryGeometry.carrier.ident_comp]

/-- Removing the double dual and double conjugate from
(ρ_{Ā}^∨)⁻¹ ∘ ρ_A gives the twist θ_A. -/
theorem twist_from_inverseDualCompRho (A : Obj) :
    boundaryOps.comp (boundaryGeometry.action.inv (boundaryOps.comp (M.eta (bordisms.bar (bordisms.bar A)))
      (M.doubleConjugation A)))
      (boundaryOps.comp (M.inverseDualIso (M.rho (bordisms.bar A))) (M.rho A)) = boundaryOps.twist A := by
  rw [M.rho_dual,← boundaryGeometry.carrier.comp_assoc (M.eta _),← boundaryGeometry.carrier.comp_assoc,
    boundaryGeometry.action.inv_comp,boundaryGeometry.carrier.ident_comp]

/-- The exchange of the two ket outputs has precisely one twist. -/
theorem exchange {A C : Obj} (f : bordisms.Hom A C) :
    boundaryOps.post (boundaryOps.pair (boundaryOps.ident (bordisms.bar A)) (M.doubleConjugation C))
        (boundaryOps.post (boundaryOps.twistedSwap C (bordisms.bar A)) (bordisms.ketBordism A C f)) =
      bordisms.ketBordism (bordisms.bar C) (bordisms.bar A) (conjugation.conj (bordisms.dag f)) := by
  erw [HermitianStructure.twisted_swap boundaryGeometry,← boundaryGeometry.action.comp,←
    boundaryGeometry.carrier.pair_comp,
    boundaryGeometry.carrier.ident_comp]
  exact M.exchangeStructure.ket_exchange_inverseDualCompRho f

theorem doubleConjugation_eq_inverseDualCompRho_twist (hd : ∀ A, boundaryOps.double A = M.doubleConjugation A)
    (A : Obj) :
    boundaryOps.double A = boundaryOps.comp (M.exchangeStructure.inverseDualCompRho A)
      (boundaryOps.twist A) := by
  change boundaryOps.double A = boundaryOps.comp (boundaryOps.comp (M.doubleConjugation A)
    (boundaryOps.twist A)) (boundaryOps.twist A)
  rw [boundaryGeometry.carrier.comp_assoc,boundaryGeometry.twist_invol,boundaryGeometry.carrier.comp_ident,hd]

end HermitianConvention

end Wormholes.Bordisms
