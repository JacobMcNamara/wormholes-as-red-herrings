module

public import Wormholes.SpatialDualConjugateRho

/-!
# The twist θ and the equations of Appendix A

In the Pin⁺ convention ρ_{X̄^∨} ∘ ρ_X = id_X and
(ρ_{X̄}^∨)⁻¹ ∘ ρ_X = θ_X. We use Xᵛ and X̄ᵛ for X^∨ and X̄^∨.

To compare with (3.19), (A.3) and the three chains in (A.6) of
v1, insert a map k : X ⟶ X̄̄ wherever those formulas identify
X and X̄̄. The result holds exactly when k is the twist followed
by the identification X = X̄̄ (`equations_iff`). Taking k to be just
the identification X = X̄̄ would force θ_X = 1 (`equations_bar_sq_iff`).
Thus k is a variable in this calculation. The formalization of
Theorem 1.1 requires no choice of k.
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
local notation "X̄ᵛ" => hermitianData.reverseArrowOfTime.obj (hermitianData.bar.obj X)

/-- The equations of v1, (3.19) = (A.3) and the three chains
in (A.6), written with a common k. `equations_unique` proves
that these equations determine k. -/
structure Equations (k : X ⟶ X̄̄) : Prop where
  twist : (ρ X ≫ ρ X̄ᵛ) ≫ eqToHom (hermitianData.doubleRhoTarget hermitianLaws.comm X) ≫ Groupoid.inv k = θ X
  conjugate_twist : hermitianData.barRho hermitianLaws X ≫ (dualFunctor).map (Groupoid.inv k) =
    Groupoid.inv (θ X̄) ≫ ρ X̄ ≫ (dualFunctor).map (Groupoid.inv k)
  barRho_invRhoAtDual : hermitianData.barRho hermitianLaws X ≫ (dualFunctor).map (Groupoid.inv k) =
    hermitianData.invRhoAtDual hermitianLaws X
  dualRho_invRhoAtDual : hermitianData.dualRho X = θ X̄ ≫ hermitianData.invRhoAtDual hermitianLaws X
  dual_bar : hermitianData.dualRho X = ρ X̄ ≫ (dualFunctor).map (Groupoid.inv k)
  dualConjugate_invRhoAtConjugateDual : hermitianData.dualConjugate hermitianLaws X k =
    hermitianData.invRhoAtConjugateDual hermitianLaws X k
  dual_twist : hermitianData.dualConjugate hermitianLaws X k = ρ X ≫ θ X̄ᵛ

include hermitianLaws in
theorem inverse_twist : Groupoid.inv (θ X) = θ X := by
  apply (cancel_mono (θ X)).mp
  rw [Groupoid.inv_comp, hermitianLaws.square]
  rfl

theorem twist_iff (k : X ⟶ X̄̄) :
    (ρ X ≫ ρ X̄ᵛ) ≫ eqToHom (hermitianData.doubleRhoTarget hermitianLaws.comm X) ≫ Groupoid.inv k = θ X ↔
      hermitianData.twistOnComponent X = k := by
  rw [← cancel_mono k, Category.assoc _ _ k, Category.assoc _ _ k, Groupoid.inv_comp,
    Category.comp_id]
  exact hermitianData.doubleRho_iff hermitianLaws X k

theorem equations_iff (k : X ⟶ X̄̄) : hermitianData.Equations hermitianLaws X k ↔
    hermitianData.twistOnComponent X = k := by
  constructor
  · intro h
    exact (hermitianData.twist_iff hermitianLaws X k).mp h.twist
  · intro h
    refine ⟨(hermitianData.twist_iff hermitianLaws X k).mpr h, ?_,
      (hermitianData.barRho_eq_invRhoAtDual_iff hermitianLaws X k).mpr h,
      hermitianData.dualRho_eq_twist_invRhoAtDual hermitianLaws X, (hermitianData.dualRho_iff X k).mpr h,
      hermitianData.dualConjugate_eq_invRhoAtConjugateDual hermitianLaws X k,
        (hermitianData.dualConjugate_iff hermitianLaws X k).mpr h⟩
    rw [hermitianData.inverse_twist hermitianLaws, hermitianData.barRho_eq, Category.assoc]

theorem equations_unique : ∃! k : X ⟶ X̄̄, hermitianData.Equations hermitianLaws X k :=
  ⟨hermitianData.twistOnComponent X, (hermitianData.equations_iff hermitianLaws X _).mpr rfl,
    fun _ hk => ((hermitianData.equations_iff hermitianLaws X _).mp hk).symm⟩

theorem equations_bar_sq_iff :
    hermitianData.Equations hermitianLaws X (eqToHom (Functor.congr_obj hermitianData.bar_sq X).symm) ↔ θ X =
      𝟙 X :=
  (hermitianData.equations_iff hermitianLaws X _).trans (hermitianData.twistOnComponent_eq_bar_sq_iff X)

include hermitianLaws in
theorem twistOnComponent_coherent : (barFunctor).map (hermitianData.twistOnComponent X) =
    hermitianData.twistOnComponent X̄ := by
  rw [twistOnComponent, twistOnComponent, (barFunctor).map_comp, hermitianLaws.bar_twist, eqToHom_map]

include hermitianLaws in
theorem twist_dual : Groupoid.inv ((dualFunctor).map (θ X)) = θ Xᵛ := by
  rw [hermitianLaws.reverseArrowOfTime_twist, hermitianData.inverse_twist hermitianLaws]

end Wormholes.Spatial.Boundary.HermitianData
