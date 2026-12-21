module

public import Wormholes.SpatialHermitianEquations

/-!
# Cancellation of ρ in the dagger

The inverse of ρ_X has source X̄^∨. For the dagger of a bordism
we also need this map on the conjugate of X^∨. The equality
commuting conjugation with duality identifies the two sources.
The two cancellation identities below are used for the double dagger.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Boundary.HermitianData

open CategoryTheory

universe u v

variable {Component : Type u} [Groupoid.{v} Component] (hermitianData : HermitianData Component)
  (hermitianLaws : hermitianData.HermitianLaws) (X : Component)

local notation "barFunctor" => hermitianData.bar
local notation "dualFunctor" => hermitianData.reverseArrowOfTime
local notation "ρ" => hermitianData.rho.hom.app
local notation "θ" => hermitianData.twistIso.hom.app
local notation "X̄" => hermitianData.bar.obj X
local notation "Xᵛ" => hermitianData.reverseArrowOfTime.obj X

/-- The inverse of ρ_X with source the conjugate of X^∨. -/
def invRho : (barFunctor).obj Xᵛ ⟶ X :=
  eqToHom (Functor.congr_obj hermitianLaws.comm X).symm ≫ Groupoid.inv (ρ X)

include hermitianLaws in
private theorem inv_twistOnComponent :
    Groupoid.inv (hermitianData.twistOnComponent X) = eqToHom (Functor.congr_obj hermitianData.bar_sq X) ≫
      θ X := by
  apply (cancel_epi (hermitianData.twistOnComponent X)).mp
  erw [Groupoid.comp_inv, ← Category.assoc, twistOnComponent, Category.assoc (θ X),
    eqToHom_trans, eqToHom_refl, Category.comp_id, hermitianLaws.square]

private theorem dualRho_as_bar :
    hermitianData.dualRho X = (barFunctor).map (ρ X) ≫ (barFunctor).map (eqToHom (Functor.congr_obj
      hermitianLaws.comm X)) ≫
      eqToHom (Functor.congr_obj hermitianData.bar_sq Xᵛ) := by
  let e : (dualFunctor).obj ((barFunctor).obj X̄) = Xᵛ := congrArg (dualFunctor).obj (Functor.congr_obj
    hermitianData.bar_sq X)
  have hn : (ρ X̄ ≫ eqToHom e) ≫ θ Xᵛ = θ X̄ ≫ ρ X̄ ≫ eqToHom e :=
    hermitianData.twistIso.hom.naturality (ρ X̄ ≫ eqToHom e)
  rw [hermitianData.dualRho_eq_rhoAtBar_comp_invTwist, rhoAtBar_comp_invTwist,
    hermitianData.inv_twistOnComponent hermitianLaws, (dualFunctor).map_comp, hermitianLaws.reverseArrowOfTime_twist,
    eqToHom_map dualFunctor,
    ← Category.assoc]
  change (ρ X̄ ≫ eqToHom e) ≫ θ Xᵛ = _
  rw [hn, hermitianData.bar_rho hermitianLaws, eqToHom_map]
  simp only [Category.assoc, eqToHom_trans]

theorem invRho_cancel :
    (barFunctor).map (hermitianData.invRho hermitianLaws X) ≫ hermitianData.dualRho X =
      eqToHom (Functor.congr_obj hermitianData.bar_sq Xᵛ) := by
  rw [invRho, hermitianData.dualRho_as_bar hermitianLaws, (barFunctor).map_comp, Category.assoc,
    ← Category.assoc ((barFunctor).map (Groupoid.inv (ρ X))), ← (barFunctor).map_comp, Groupoid.inv_comp,
    (barFunctor).map_id, Category.id_comp, ← Category.assoc, ← (barFunctor).map_comp, eqToHom_trans,
    eqToHom_refl, (barFunctor).map_id, Category.id_comp]

theorem dualRho_cancel :
    (barFunctor).map (hermitianData.dualRho X) ≫ hermitianData.invRho hermitianLaws X =
      eqToHom (Functor.congr_obj hermitianData.bar_sq X) := by
  have hBB : (barFunctor).map ((barFunctor).map (hermitianData.invRho hermitianLaws X)) =
      eqToHom (Functor.congr_obj hermitianData.bar_sq ((barFunctor).obj Xᵛ)) ≫
        hermitianData.invRho hermitianLaws X ≫
        eqToHom (Functor.congr_obj hermitianData.bar_sq X).symm :=
    Functor.congr_hom hermitianData.bar_sq (hermitianData.invRho hermitianLaws X)
  have hh := (barFunctor).congr_map (hermitianData.invRho_cancel hermitianLaws X)
  rw [(barFunctor).map_comp, eqToHom_map] at hh
  have hn : hermitianData.invRho hermitianLaws X ≫ eqToHom (Functor.congr_obj hermitianData.bar_sq X).symm ≫
      (barFunctor).map (hermitianData.dualRho X) = 𝟙 _ := by
    apply (cancel_epi (eqToHom (Functor.congr_obj hermitianData.bar_sq ((barFunctor).obj Xᵛ)))).mp
    erw [Category.comp_id, ← Category.assoc (hermitianData.invRho hermitianLaws X), ← Category.assoc, ← hBB]
    exact hh
  apply (cancel_mono (eqToHom (Functor.congr_obj hermitianData.bar_sq X).symm ≫
    (barFunctor).map (hermitianData.dualRho X))).mp
  rw [Category.assoc, hn, Category.comp_id, ← Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp]

end Wormholes.Spatial.Boundary.HermitianData
