module

public import Wormholes.SourceHermitianIdentities
public import Wormholes.SpatialHermitianEquations

/-!
# Conjugation of ρ in the Pin⁺ convention

In the first equality of (A.6) the conjugate of ρ_X composed
with θ_{X̄} is ρ_{X̄}. With conjugation and duality commuting
and θ_X = (ρ_{X̄}^∨)⁻¹ ∘ ρ_X, this equation is equivalent to
ρ_{X̄^∨} ∘ ρ_X = id_X. In particular θ² = 1 follows.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Boundary.HermitianData

open CategoryTheory
universe u v

variable {Component : Type u} [Groupoid.{v} Component] (hermitianData : HermitianData Component)
  (hc : hermitianData.bar ⋙ hermitianData.reverseArrowOfTime = hermitianData.reverseArrowOfTime ⋙
    hermitianData.bar)

local notation "barFunctor" => hermitianData.bar
local notation "dualFunctor" => hermitianData.reverseArrowOfTime
local notation "ρ" => hermitianData.rho.hom.app
local notation "θ" => hermitianData.twistIso.hom.app

/-- The equation ρ̄_X ∘ θ_{X̄} = ρ_{X̄} of (A.6), with the
identification of the conjugate of X̄^∨ with X̄̄^∨ made explicit. -/
def ConjugatesRho (hc : hermitianData.bar ⋙ hermitianData.reverseArrowOfTime =
    hermitianData.reverseArrowOfTime ⋙ hermitianData.bar) : Prop :=
  ∀ X, θ ((barFunctor).obj X) ≫ (barFunctor).map (ρ X) =
    ρ ((barFunctor).obj X) ≫ eqToHom (Functor.congr_obj hc ((barFunctor).obj X))

theorem hermitianLaws_iff_conjugatesRho : hermitianData.HermitianLaws ↔ hermitianData.ConjugatesRho hc := by
  constructor
  · intro L X
    erw [hermitianData.bar_rho L, ← Category.assoc, L.square, Category.id_comp]
  · intro h
    apply hermitianData.hermitianLaws_of_doubleRho hc
    intro X
    have hn : θ X ≫ ρ X = ρ X ≫ θ ((dualFunctor).obj ((barFunctor).obj X)) :=
      (hermitianData.twistIso.hom.naturality (ρ X)).symm
    rw [← hermitianData.at_rho X, ← cancel_epi (θ X), ← Category.assoc, ← Category.assoc, hn,
      Category.assoc (ρ X), ← hermitianData.dual_twist_of_inverseDualCompRho, ← (dualFunctor).map_comp, h X,
      (dualFunctor).map_comp, eqToHom_map, ← Category.assoc (ρ X), hermitianData.inverseDualCompRho_eq_twist]
    simp only [Category.assoc, eqToHom_trans]

/-- The twist squares to the identity. Composing ρ_{X̄^∨} ∘ ρ_X
with the inverse of θ_X : X ⟶ X̄̄ therefore gives θ_X. -/
def TwistIdentities (hc : hermitianData.bar ⋙ hermitianData.reverseArrowOfTime =
    hermitianData.reverseArrowOfTime ⋙ hermitianData.bar) : Prop :=
  ∀ X, θ X ≫ θ X = 𝟙 X ∧
    (ρ X ≫ ρ ((dualFunctor).obj ((barFunctor).obj X))) ≫ eqToHom (hermitianData.doubleRhoTarget hc X) ≫
      Groupoid.inv (hermitianData.twistOnComponent X) = θ X

theorem hermitianLaws_iff_twistIdentities : hermitianData.HermitianLaws ↔ hermitianData.TwistIdentities hc := by
  constructor
  · intro L X
    exact ⟨L.square X, (hermitianData.twist_iff L X _).mpr rfl⟩
  · intro h
    apply hermitianData.hermitianLaws_of_doubleRho hc
    intro X
    obtain ⟨hs, he⟩ := h X
    rw [← cancel_mono (hermitianData.twistOnComponent X), Category.assoc _ _ (hermitianData.twistOnComponent X),
      Category.assoc _ _ (hermitianData.twistOnComponent X), Groupoid.inv_comp, Category.comp_id] at he
    erw [he, twistOnComponent, ← Category.assoc, hs, Category.id_comp]

end Wormholes.Spatial.Boundary.HermitianData
