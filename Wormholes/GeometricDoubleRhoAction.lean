module

public import Wormholes.GeometricExchange

/-!
# Checking the Pin⁺ identities for ρ by a faithful action on sets

After identifying double duals and double conjugates, the identities
are ρ_{Ā^∨} ∘ ρ_A = id_A and (ρ_{Ā}^∨)⁻¹ ∘ ρ_A = θ_A. To prove them,
compare the actions of the unitary isomorphisms in common coordinates.
For example, PinPlusRhoAction uses lifted frames.
-/

@[expose] public noncomputable section

namespace Wormholes.Bordisms.HermitianStructure

universe u v r i a

open TracePairingData

variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]
  [TopologicalSpace Closed] {bordisms : Bordisms.{u,v,r} Closed Obj} {cylinders : bordisms.Cylinders}
  {ht : cylinders.Thermal} {conjugation : Conjugation cylinders} {boundaryOps : BoundaryOps.{i}
    (cylinders.ketBordisms ht conjugation)}
  {boundaryGeometry : boundaryOps.BoundaryGeometry.{a}} (hermitianStructure :
    HermitianStructure boundaryGeometry) (A : Obj)

local notation "m" => boundaryGeometry.carrier.map
local notation "conjugateBoundary" => bordisms.bar
local notation "dualBoundary" => hermitianStructure.dual

variable (u : boundaryOps.Iso A (bordisms.bar (bordisms.bar A)))
  {X : Type*} (e₀ : boundaryGeometry.carrier.carrier A → X)
  (e₁ : boundaryGeometry.carrier.carrier (hermitianStructure.dual (bordisms.bar A)) → X)
  (e₂ : boundaryGeometry.carrier.carrier (bordisms.bar (bordisms.bar A)) → X)
  (e₃ : boundaryGeometry.carrier.carrier (hermitianStructure.dual (hermitianStructure.dual (bordisms.bar
    (bordisms.bar A)))) → X)
  (hi : Function.Injective e₂) (hu : ∀ x, e₂ (boundaryGeometry.carrier.map u x) = e₀ x)
  (he : ∀ x, e₃ (boundaryGeometry.carrier.map (hermitianStructure.eta (bordisms.bar (bordisms.bar A))) x) = e₂ x)
  (f : X → X) (hf : ∀ x, e₁ (boundaryGeometry.carrier.map (hermitianStructure.rho A) x) = f (e₀ x))

include hi hu he hf in
theorem inverseDualCompRho_of_action (g z : X → X)
    (hg : ∀ x, e₃ (m (hermitianStructure.inverseDualIso (hermitianStructure.rho (conjugateBoundary A))) x) =
      g (e₁ x))
    (hz : ∀ x, e₀ (m (boundaryOps.twist A) x) = z (e₀ x))
    (hgf : ∀ x, g (f x) = z x) :
    hermitianStructure.inverseDualCompRho A = boundaryOps.comp u (boundaryOps.twist A) := by
  apply boundaryGeometry.carrier.ext
  intro x
  apply hi
  rw [← he (m (hermitianStructure.inverseDualCompRho A)
    x), ← boundaryGeometry.carrier.comp, ← hermitianStructure.rho_dual, boundaryGeometry.carrier.comp,
    hg, hf, hgf, boundaryGeometry.carrier.comp, hu, hz]

variable (commute : ∀ X, boundaryOps.Iso (bordisms.bar (hermitianStructure.dual X))
  (hermitianStructure.dual (bordisms.bar X)))

theorem eta_doubleRho :
    boundaryOps.comp (hermitianStructure.eta (conjugateBoundary (conjugateBoundary A)))
      (hermitianStructure.doubleRho commute A) =
      boundaryOps.comp (hermitianStructure.inverseDualIso (commute (conjugateBoundary A)))
        (boundaryOps.comp (hermitianStructure.rho (dualBoundary (conjugateBoundary A)))
        (hermitianStructure.rho A)) := by
  rw [doubleRho, ← boundaryGeometry.carrier.comp_assoc, boundaryGeometry.action.comp_inv,
    boundaryGeometry.carrier.ident_comp]

include hi hu he hf in
theorem doubleRho_of_action (k : X → X)
    (hk : ∀ x, e₃ (m (hermitianStructure.inverseDualIso (commute (conjugateBoundary A)))
      (m (hermitianStructure.rho (dualBoundary (conjugateBoundary A))) x)) = k (e₁ x))
    (hkf : ∀ x, k (f x) = x) :
    hermitianStructure.doubleRho commute A = u := by
  apply boundaryGeometry.carrier.ext
  intro x
  apply hi
  rw [← he (m (hermitianStructure.doubleRho commute A) x), ← boundaryGeometry.carrier.comp,
    hermitianStructure.eta_doubleRho,
    boundaryGeometry.carrier.comp, boundaryGeometry.carrier.comp, hk, hf, hkf, hu]

theorem exchange_of_twist_eq
    (hk : hermitianStructure.inverseDualCompRho A = boundaryOps.comp (boundaryOps.double A)
      (boundaryOps.twist A)) (w : bordisms.Hom A A) :
    boundaryOps.post (boundaryOps.exchange A) (bordisms.ketBordism A A w) =
      bordisms.ketBordism (conjugateBoundary A) (conjugateBoundary A) (conjugation.conj (bordisms.dag w)) := by
  erw [exchange_eq_swap_twist boundaryGeometry, ← hk]
  exact hermitianStructure.ket_exchange_inverseDualCompRho w

theorem doubleRho_eq_comp_twist
    (hk : hermitianStructure.inverseDualCompRho A = boundaryOps.comp u (boundaryOps.twist A))
      (hr : hermitianStructure.doubleRho commute A = u) :
    hermitianStructure.doubleRho commute A = boundaryOps.comp (hermitianStructure.inverseDualCompRho A)
      (boundaryOps.twist A) := by
  rw [hr, hk, boundaryGeometry.carrier.comp_assoc, boundaryGeometry.twist_invol,
    boundaryGeometry.carrier.comp_ident]

end Wormholes.Bordisms.HermitianStructure
