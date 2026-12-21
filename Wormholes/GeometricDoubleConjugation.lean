module

public import Wormholes.GeometricAntiunitaryTest

/-!
# Conjugating the Hermitian structure in (A.6)

Use the Pin⁺ formula for the conjugate of ρ_A. After commuting
conjugation and duality it is a map v with domain Ā. The equations
below express involutivity of 𝒯̂ by composing ρ_A with the inverse
dual of v. The additional unitarity identity gives precisely
ρ_{Ā^∨} ∘ ρ_A = id_A.
-/

@[expose] public noncomputable section

namespace Wormholes.Bordisms.HermitianStructure

open Filter
open scoped Topology

open TracePairingData TracePairingData.CBU

universe u v r i a

variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]
  [TopologicalSpace Closed] {bordisms : Bordisms.{u,v,r} Closed Obj} {cylinders : bordisms.Cylinders}
  {ht : cylinders.Thermal} {conjugation : Conjugation cylinders} {boundaryOps : BoundaryOps.{i}
    (cylinders.ketBordisms ht conjugation)}
  {boundaryGeometry : boundaryOps.BoundaryGeometry.{a}} (hermitianStructure :
    HermitianStructure boundaryGeometry) (A : Obj)

local notation "conjugateBoundary" => bordisms.bar

variable (h : A = bordisms.bar (bordisms.bar A))

variable (v : boundaryOps.Iso (bordisms.bar A) (hermitianStructure.dual (bordisms.bar (bordisms.bar A))))
  (hv : v = boundaryOps.comp (hermitianStructure.rho (bordisms.bar A)) (boundaryOps.twist (bordisms.bar A)))
  (hd : ∀ {X Y Z} (f : boundaryOps.Iso Y Z) (g : boundaryOps.Iso X Y),
    hermitianStructure.inverseDualIso (boundaryOps.comp f g) = boundaryOps.comp
      (hermitianStructure.inverseDualIso f) (hermitianStructure.inverseDualIso g))
  (htw : hermitianStructure.inverseDualIso (boundaryOps.twist (bordisms.bar A)) = boundaryOps.twist
    (hermitianStructure.dual (bordisms.bar A)))
  (hn : boundaryOps.comp (boundaryOps.twist (hermitianStructure.dual (bordisms.bar A)))
    (hermitianStructure.rho A) =
    boundaryOps.comp (hermitianStructure.rho A) (boundaryOps.twist A))

include hv hd htw hn

theorem conjugate_dual_comp :
    boundaryOps.comp (hermitianStructure.inverseDualIso v) (hermitianStructure.rho A) =
      boundaryOps.comp (hermitianStructure.eta (conjugateBoundary (conjugateBoundary A)))
        (boundaryOps.comp (hermitianStructure.inverseDualCompRho A) (boundaryOps.twist A)) := by
  rw [hv, hd, htw, boundaryGeometry.carrier.comp_assoc, hn, ← boundaryGeometry.carrier.comp_assoc,
    hermitianStructure.rho_dual, boundaryGeometry.carrier.comp_assoc]

theorem 𝒯SquareIso_eq_iff_conjugate_dual :
    hermitianStructure.𝒯SquareIso A h = boundaryOps.ident A ↔
      boundaryOps.comp (hermitianStructure.inverseDualIso v) (hermitianStructure.rho A) =
        boundaryOps.comp (hermitianStructure.eta (conjugateBoundary (conjugateBoundary A)))
          (identityAlong boundaryOps h) := by
  rw [hermitianStructure.conjugate_dual_comp A v hv hd htw hn]
  constructor
  · intro hr
    rw [← hermitianStructure.transport_𝒯SquareIso A h, hr, boundaryGeometry.carrier.comp_ident]
  · intro hc
    have he := congrArg (boundaryOps.comp (boundaryGeometry.action.inv (hermitianStructure.eta
      (conjugateBoundary (conjugateBoundary A))))) hc
    rw [← boundaryGeometry.carrier.comp_assoc, boundaryGeometry.action.inv_comp,
      boundaryGeometry.carrier.ident_comp,
      ← boundaryGeometry.carrier.comp_assoc, boundaryGeometry.action.inv_comp,
        boundaryGeometry.carrier.ident_comp] at he
    rw [𝒯SquareIso, he, boundaryGeometry.action.inv_comp]

variable (commute : ∀ X, boundaryOps.Iso (bordisms.bar (hermitianStructure.dual X))
  (hermitianStructure.dual (bordisms.bar X)))
  (hu : hermitianStructure.inverseDualIso v =
    boundaryOps.comp (hermitianStructure.inverseDualIso (commute (bordisms.bar A)))
      (hermitianStructure.rho (hermitianStructure.dual (bordisms.bar A))))

include hu

theorem doubleRho_from_conjugate :
    hermitianStructure.doubleRho commute A = boundaryOps.comp (hermitianStructure.inverseDualCompRho A)
      (boundaryOps.twist A) := by
  have he := hermitianStructure.conjugate_dual_comp A v hv hd htw hn
  rw [hu, boundaryGeometry.carrier.comp_assoc, ← hermitianStructure.eta_doubleRho A commute] at he
  have hcancel := congrArg (boundaryOps.comp (boundaryGeometry.action.inv (hermitianStructure.eta
    (conjugateBoundary (conjugateBoundary A))))) he
  rw [← boundaryGeometry.carrier.comp_assoc, boundaryGeometry.action.inv_comp,
    boundaryGeometry.carrier.ident_comp,
    ← boundaryGeometry.carrier.comp_assoc, boundaryGeometry.action.inv_comp,
      boundaryGeometry.carrier.ident_comp] at hcancel
  exact hcancel

theorem 𝒯SquareIso_eq_iff_doubleRho :
    hermitianStructure.𝒯SquareIso A h = boundaryOps.ident A ↔ hermitianStructure.doubleRho commute A =
      identityAlong boundaryOps h := by
  rw [hermitianStructure.doubleRho_from_conjugate A v hv hd htw hn commute hu]
  constructor
  · intro hr
    rw [← hermitianStructure.transport_𝒯SquareIso A h, hr, boundaryGeometry.carrier.comp_ident]
  · intro he
    rw [𝒯SquareIso, he, boundaryGeometry.action.inv_comp]

end Wormholes.Bordisms.HermitianStructure
