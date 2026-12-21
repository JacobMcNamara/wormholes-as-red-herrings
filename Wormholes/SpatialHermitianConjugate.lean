module

public import Wormholes.SpatialDoubleRho

/-!
# Conjugating the Hermitian structure (Appendix A)

The conjugate of ρ_X is ρ_{X̄} ∘ θ_{X̄}, as in (A.6) since θ² = 1.
`bar_rho` displays the identification of the target with X̄̄^∨.
For the 𝓧-manifolds in Theorem 1.1, `HermitianChoice.hermitianLaws`
derives the hypotheses used here from the admissible Hermitian
structures and the Pin⁺ convention.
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

structure HermitianLaws : Prop where
  comm : hermitianData.bar ⋙ hermitianData.reverseArrowOfTime = hermitianData.reverseArrowOfTime ⋙
    hermitianData.bar
  doubleRho_id : hermitianData.DoubleRhoIsIdentity comm
  square : ∀ X, hermitianData.twistIso.hom.app X ≫ hermitianData.twistIso.hom.app X = 𝟙 X
  reverseArrowOfTime_twist : ∀ X, hermitianData.reverseArrowOfTime.map (hermitianData.twistIso.hom.app X) =
    hermitianData.twistIso.hom.app (hermitianData.reverseArrowOfTime.obj X)
  bar_twist : ∀ X, hermitianData.bar.map (hermitianData.twistIso.hom.app X) = hermitianData.twistIso.hom.app
    (hermitianData.bar.obj X)

variable (hermitianLaws : hermitianData.HermitianLaws) (X : Component)

/-- θ_X on one component with the target written as X̄̄. -/
def twistOnComponent : X ⟶ (barFunctor).obj ((barFunctor).obj X) :=
  θ X ≫ eqToHom (Functor.congr_obj hermitianData.bar_sq X).symm

theorem inverseDualCompRho_eq_twistOnComponent :
    ρ X ≫ (dualFunctor).map (ρ ((barFunctor).obj X)) =
      hermitianData.twistOnComponent X ≫ eqToHom (Functor.congr_obj hermitianData.reverseArrowOfTime_sq
        ((barFunctor).obj ((barFunctor).obj X))).symm := by
  rw [twistOnComponent, Category.assoc]
  exact hermitianData.inverseDualCompRho_eq_twist X

theorem twistOnComponent_unique (k : X ⟶ (barFunctor).obj ((barFunctor).obj X)) :
    ρ X ≫ (dualFunctor).map (ρ ((barFunctor).obj X)) =
      k ≫ eqToHom (Functor.congr_obj hermitianData.reverseArrowOfTime_sq ((barFunctor).obj ((barFunctor).obj
        X))).symm ↔ hermitianData.twistOnComponent X = k := by
  rw [hermitianData.inverseDualCompRho_eq_twistOnComponent, cancel_mono]

theorem at_rho :
    (dualFunctor).map ((barFunctor).map (ρ X)) = ρ ((dualFunctor).obj ((barFunctor).obj X)) :=
  (cancel_epi (ρ X)).mp (hermitianData.rho.hom.naturality (ρ X)).symm

include hermitianLaws

theorem twist_twistOnComponent :
    θ X ≫ hermitianData.twistOnComponent X = eqToHom (Functor.congr_obj hermitianData.bar_sq X).symm := by
  erw [twistOnComponent, ← Category.assoc, hermitianLaws.square, Category.id_comp]

theorem doubleRho_iff (k : X ⟶ (barFunctor).obj ((barFunctor).obj X)) :
    (ρ X ≫ ρ ((dualFunctor).obj ((barFunctor).obj X))) ≫ eqToHom (hermitianData.doubleRhoTarget
      hermitianLaws.comm X) = θ X ≫ k ↔
      hermitianData.twistOnComponent X = k := by
  rw [hermitianLaws.doubleRho_id X, ← hermitianData.twist_twistOnComponent hermitianLaws, cancel_epi]

theorem bar_rho :
    (barFunctor).map (ρ X) = θ ((barFunctor).obj X) ≫ ρ ((barFunctor).obj X) ≫
      eqToHom (Functor.congr_obj hermitianLaws.comm ((barFunctor).obj X)) := by
  suffices h : (dualFunctor).map ((barFunctor).map (ρ X)) =
      (dualFunctor).map (θ ((barFunctor).obj X) ≫ ρ ((barFunctor).obj X) ≫
        eqToHom (Functor.congr_obj hermitianLaws.comm ((barFunctor).obj X))) by
    have hh := congrArg (dualFunctor).map h
    rw [← Functor.comp_map, ← Functor.comp_map] at hh
    exact (show (dualFunctor ⋙ dualFunctor).Faithful by rw [hermitianData.reverseArrowOfTime_sq]; infer_instance).map_injective hh
  rw [hermitianData.at_rho, (dualFunctor).map_comp, (dualFunctor).map_comp, hermitianLaws.reverseArrowOfTime_twist]
  apply (cancel_epi (ρ X)).mp
  apply (cancel_mono (eqToHom (hermitianData.doubleRhoTarget hermitianLaws.comm X))).mp
  rw [hermitianLaws.doubleRho_id X, ← Category.assoc (ρ X) (θ _), show ρ X ≫ θ ((dualFunctor).obj
    ((barFunctor).obj X)) =
    θ X ≫ ρ X from hermitianData.twistIso.hom.naturality (ρ X)]
  simp only [Category.assoc]
  erw [← Category.assoc (ρ X) ((dualFunctor).map _), hermitianData.inverseDualCompRho_eq_twistOnComponent,
    Category.assoc,
    ← Category.assoc (θ X) (hermitianData.twistOnComponent X), hermitianData.twist_twistOnComponent
      hermitianLaws, eqToHom_map]
  simp only [eqToHom_trans]

end Wormholes.Spatial.Boundary.HermitianData
