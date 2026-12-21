module

public import Wormholes.GeometricDoubleRhoMap
public import Wormholes.GeometricAntiunitaryTest

/-!
# Testing the square of 𝒯̂ on boundary isomorphisms

Evaluate ρ_A, (ρ_{Ā}^∨)⁻¹ and θ_A in a groupoid. Identify Ā̄^∨∨
with Ā̄ by η⁻¹ and Ā̄ with A by the given equality. If the action
on automorphisms of A is injective, the equation in the groupoid
detects equality of the original isomorphisms.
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

open CategoryTheory

variable {C : Type*} [Groupoid C] (F : Obj → C)
  (m : ∀ {R S}, boundaryOps.Iso R S → (F R ⟶ F S))
  (hc : ∀ {R S U} (u : boundaryOps.Iso S U) (v : boundaryOps.Iso R S), m (boundaryOps.comp u v) = m v ≫ m u)
  {X Y Z T : C} (e₀ : F A ⟶ X) (e₁ : F (hermitianStructure.dual (bordisms.bar A)) ⟶ Y)
  (e₃ : F (hermitianStructure.dual (hermitianStructure.dual (bordisms.bar (bordisms.bar A)))) ⟶ T)
  (f : X ⟶ Y) (g : Y ⟶ T) (l : T ⟶ Z) (q : X ⟶ Z) (z : X ⟶ X)
  (hf : m (hermitianStructure.rho A) ≫ e₁ = e₀ ≫ f)
  (hg : m (hermitianStructure.inverseDualIso (hermitianStructure.rho (bordisms.bar A))) ≫ e₃ = e₁ ≫ g)
  (he : m (identityAlong boundaryOps h) ≫ m (hermitianStructure.eta (bordisms.bar (bordisms.bar A))) ≫ e₃ ≫
    l = e₀ ≫ q)
  (hz : m (boundaryOps.twist A) ≫ e₀ = e₀ ≫ z)

include hc hf hg he hz

theorem map_𝒯SquareIso_iff_legs :
    m (hermitianStructure.𝒯SquareIso A h) = 𝟙 (F A) ↔ f ≫ g ≫ l = z ≫ q := by
  let e₂ := m (hermitianStructure.eta (conjugateBoundary (conjugateBoundary A))) ≫ e₃ ≫ l
  have hid : m (identityAlong boundaryOps h) ≫ e₂ = e₀ ≫ q := he
  have hInverseDual := hermitianStructure.map_inverseDualCompRho A F m hc e₀ e₁ e₂ e₃ f l hf rfl g hg
  rw [hermitianStructure.map_𝒯SquareIso_eq_ident_iff A h F m hc, ← cancel_mono e₂, hInverseDual, hc,
    Category.assoc, hid, ← Category.assoc (m (boundaryOps.twist A)), hz, Category.assoc, cancel_epi]

theorem 𝒯SquareIso_iff_legs_of_injective
    (hi : Function.Injective (m (R := A) (S := A))) :
    hermitianStructure.𝒯SquareIso A h = boundaryOps.ident A ↔ f ≫ g ≫ l = z ≫ q := by
  have hι : m (boundaryOps.ident A) = 𝟙 (F A) := by
    apply (cancel_mono (m (boundaryOps.ident A))).mp
    rw [← hc, boundaryGeometry.carrier.ident_comp, Category.id_comp]
  rw [← hi.eq_iff, hι]
  exact hermitianStructure.map_𝒯SquareIso_iff_legs A h F m hc e₀ e₁ e₃ f g l q z hf hg he hz

end Wormholes.Bordisms.HermitianStructure
