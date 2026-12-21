module

public import Wormholes.SpatialHermitianConjugate
public import Wormholes.SpatialReverseArrowOfTimeRho
public import Wormholes.SpatialHermitianDual

/-!
# Hermitian structures and duality in Appendix A (Pin⁺ convention)

On the groupoid of spatial manifolds the functor reversing the
arrow of time acts on isomorphisms by f ↦ (f^∨)⁻¹. Taking the
inverse gives f^∨. We display the identifications expressing
B̄̄ = B, B^∨∨ = B and commutation of conjugation with duality.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Boundary.HermitianData

open CategoryTheory

universe w u v

variable {Component : Type u} [Groupoid.{v} Component] (hermitianData : HermitianData Component)

local notation "barFunctor" => hermitianData.bar
local notation "dualFunctor" => hermitianData.reverseArrowOfTime
local notation "ρ" => hermitianData.rho.hom.app
local notation "θ" => hermitianData.twistIso.hom.app

variable (hermitianLaws : hermitianData.HermitianLaws) (X : Component)

local notation "X̄" => hermitianData.bar.obj X
local notation "X̄̄" => hermitianData.bar.obj (hermitianData.bar.obj X)
local notation "Xᵛ" => hermitianData.reverseArrowOfTime.obj X
local notation "η" => fun A => eqToHom (Eq.symm (Functor.congr_obj hermitianData.reverseArrowOfTime_sq A))

/-- The conjugate ρ̄_X with codomain X̄̄^∨. Here Xᵛ denotes X^∨. -/
def barRho : X̄ ⟶ (dualFunctor).obj X̄̄ :=
  (barFunctor).map (ρ X) ≫ eqToHom (Functor.congr_obj hermitianLaws.comm X̄).symm

/-- The structure ρ_{X^∨} with codomain X̄^∨∨. -/
def rhoAtDual : Xᵛ ⟶ (dualFunctor).obj ((dualFunctor).obj X̄) :=
  ρ Xᵛ ≫ (dualFunctor).map (eqToHom (Functor.congr_obj hermitianLaws.comm X).symm)

/-- Conjugate ρ_X, then use the inverse twist to identify the
target with X^∨. -/
def barRho_comp_invTwist : X̄ ⟶ Xᵛ :=
  hermitianData.barRho hermitianLaws X ≫ (dualFunctor).map (Groupoid.inv (hermitianData.twistOnComponent X))

/-- The Hermitian structure ρ_{X̄}, followed by the same map to X^∨. -/
def rhoAtBar_comp_invTwist : X̄ ⟶ Xᵛ :=
  ρ X̄ ≫ (dualFunctor).map (Groupoid.inv (hermitianData.twistOnComponent X))

/-- The dual ρ_X^∨ : X̄ ⟶ X^∨ in (A.6). -/
def dualRho : X̄ ⟶ Xᵛ := (η) X̄ ≫ Groupoid.inv ((dualFunctor).map (ρ X))

/-- The inverse of ρ_{X^∨} with domain X̄. -/
def invRhoAtDual : X̄ ⟶ Xᵛ := (η) X̄ ≫ Groupoid.inv (hermitianData.rhoAtDual hermitianLaws X)

theorem barRho_eq :
    hermitianData.barRho hermitianLaws X = θ X̄ ≫ ρ X̄ := by
  rw [barRho, hermitianData.bar_rho hermitianLaws, Category.assoc, Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id]

theorem reverseArrowOfTime_map_rho :
    (dualFunctor).map (ρ X) = θ Xᵛ ≫ hermitianData.rhoAtDual hermitianLaws X :=
  reverseArrowOfTime_map_rho_of_bar_rho barFunctor dualFunctor hermitianData.twistIso hermitianData.rho
    hermitianData.bar_sq hermitianLaws.comm (hermitianData.bar_rho hermitianLaws) X

theorem dualRho_eq_rhoAtBar_comp_invTwist : hermitianData.dualRho X = hermitianData.rhoAtBar_comp_invTwist X :=
  hermitian_dual dualFunctor hermitianData.reverseArrowOfTime_sq (ρ X) (ρ X̄)
    (hermitianData.twistOnComponent X) (hermitianData.inverseDualCompRho_eq_twistOnComponent X)

theorem barRho_comp_invTwist_eq :
    hermitianData.barRho_comp_invTwist hermitianLaws X = θ X̄ ≫ hermitianData.rhoAtBar_comp_invTwist X := by
  rw [barRho_comp_invTwist, barRho_eq, Category.assoc]
  rfl

theorem barRho_comp_invTwist_eq_invRhoAtDual :
    hermitianData.barRho_comp_invTwist hermitianLaws X = hermitianData.invRhoAtDual hermitianLaws X := by
  rw [barRho_comp_invTwist_eq, ← dualRho_eq_rhoAtBar_comp_invTwist,
    ← show hermitianData.dualRho X ≫ θ Xᵛ = θ X̄ ≫
      hermitianData.dualRho X from hermitianData.twistIso.hom.naturality (hermitianData.dualRho X)]
  apply (cancel_mono (hermitianData.rhoAtDual hermitianLaws X)).mp
  rw [Category.assoc, ← hermitianData.reverseArrowOfTime_map_rho hermitianLaws, dualRho, invRhoAtDual]
  simp only [Category.assoc, Groupoid.inv_comp, Category.comp_id]

theorem dualRho_eq_twist_invRhoAtDual :
    hermitianData.dualRho X = θ X̄ ≫ hermitianData.invRhoAtDual hermitianLaws X := by
  erw [← hermitianData.barRho_comp_invTwist_eq_invRhoAtDual hermitianLaws,
    hermitianData.barRho_comp_invTwist_eq, ← Category.assoc,
    hermitianLaws.square, Category.id_comp, hermitianData.dualRho_eq_rhoAtBar_comp_invTwist]

end Wormholes.Spatial.Boundary.HermitianData
