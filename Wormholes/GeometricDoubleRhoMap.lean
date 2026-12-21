module

public import Wormholes.GeometricDoubleRhoAction

/-!
# Computing the composites of ρ after applying a map of groupoids

The map need only preserve composition. This allows tests on a
chosen part of an 𝓧-structure, such as its frame bundle. To deduce
an equality of 𝓧-isomorphisms from equality of the images one needs
an additional injectivity statement.
-/

@[expose] public noncomputable section

namespace Wormholes.Bordisms.HermitianStructure

open Filter
open scoped Topology

open CategoryTheory TracePairingData

universe u v r i a

variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]
  [TopologicalSpace Closed] {bordisms : Bordisms.{u,v,r} Closed Obj} {cylinders : bordisms.Cylinders}
  {ht : cylinders.Thermal} {conjugation : Conjugation cylinders} {boundaryOps : BoundaryOps.{i}
    (cylinders.ketBordisms ht conjugation)}
  {boundaryGeometry : boundaryOps.BoundaryGeometry.{a}} (hermitianStructure :
    HermitianStructure boundaryGeometry) (A : Obj)

local notation "conjugateBoundary" => bordisms.bar
local notation "dualBoundary" => hermitianStructure.dual

variable {C : Type*} [Category C] (F : Obj → C)
  (m : ∀ {R S}, boundaryOps.Iso R S → (F R ⟶ F S))
  (hc : ∀ {R S U} (u : boundaryOps.Iso S U) (v : boundaryOps.Iso R S), m (boundaryOps.comp u v) = m v ≫ m u)
  {X Y Z T : C} (e₀ : F A ⟶ X) (e₁ : F (hermitianStructure.dual (bordisms.bar A)) ⟶ Y)
  (e₂ : F (bordisms.bar (bordisms.bar A)) ⟶ Z)
  (e₃ : F (hermitianStructure.dual (hermitianStructure.dual (bordisms.bar (bordisms.bar A)))) ⟶ T)
  (f : X ⟶ Y) (l : T ⟶ Z)
  (hf : m (hermitianStructure.rho A) ≫ e₁ = e₀ ≫ f)
  (he : m (hermitianStructure.eta (bordisms.bar (bordisms.bar A))) ≫ e₃ ≫ l = e₂)

include hc hf he

theorem map_rho_comp (s : boundaryOps.Iso A (conjugateBoundary (conjugateBoundary A)))
    (v : boundaryOps.Iso (dualBoundary (conjugateBoundary A)) (dualBoundary (dualBoundary (conjugateBoundary
    (conjugateBoundary A)))))
    (hs : boundaryOps.comp (hermitianStructure.eta (conjugateBoundary (conjugateBoundary A))) s =
      boundaryOps.comp v (hermitianStructure.rho A))
    (g : Y ⟶ T) (hg : m v ≫ e₃ = e₁ ≫ g) :
    m s ≫ e₂ = e₀ ≫ f ≫ g ≫ l := by
  rw [← he, ← Category.assoc, ← hc, hs, hc, Category.assoc,
    ← Category.assoc (m v), hg, Category.assoc, ← Category.assoc, hf, Category.assoc]

theorem map_inverseDualCompRho (g : Y ⟶ T)
    (hg : m (hermitianStructure.inverseDualIso (hermitianStructure.rho (conjugateBoundary A))) ≫ e₃ = e₁ ≫ g) :
    m (hermitianStructure.inverseDualCompRho A) ≫ e₂ = e₀ ≫ f ≫ g ≫ l :=
  hermitianStructure.map_rho_comp A F m hc e₀ e₁ e₂ e₃ f l hf he _ _ (hermitianStructure.rho_dual A).symm g hg

theorem map_doubleRho (commute : ∀ U, boundaryOps.Iso (conjugateBoundary (dualBoundary U))
    (dualBoundary (conjugateBoundary U))) (k : Y ⟶ T)
    (hk : m (hermitianStructure.rho (dualBoundary (conjugateBoundary A))) ≫
      m (hermitianStructure.inverseDualIso (commute (conjugateBoundary A))) ≫ e₃ = e₁ ≫ k) :
    m (hermitianStructure.doubleRho commute A) ≫ e₂ = e₀ ≫ f ≫ k ≫ l := by
  apply hermitianStructure.map_rho_comp A F m hc e₀ e₁ e₂ e₃ f l hf he _
    (boundaryOps.comp (hermitianStructure.inverseDualIso (commute (conjugateBoundary A)))
      (hermitianStructure.rho (dualBoundary (conjugateBoundary A)))) _ k
  · rw [hc, Category.assoc, hk]
  · rw [hermitianStructure.eta_doubleRho, boundaryGeometry.carrier.comp_assoc]

end Wormholes.Bordisms.HermitianStructure
