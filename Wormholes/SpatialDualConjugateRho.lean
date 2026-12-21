module

public import Wormholes.SpatialHermitianAppendix

/-!
# The dual of the conjugate of ρ_X in (A.6)

Write X̄ᵛ for X̄^∨. Precompose both sides of the last chain of
(A.6) in v1 with k : X ⟶ X̄̄. The first equality holds for all k,
and the second determines k to be the twist, with the codomain
written as X̄̄. See `equations_iff` in SpatialHermitianEquations.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Boundary.HermitianData

open CategoryTheory

universe w u v

variable {Component : Type u} [Groupoid.{v} Component] (hermitianData : HermitianData Component)

local notation "dualFunctor" => hermitianData.reverseArrowOfTime
local notation "ρ" => hermitianData.rho.hom.app
local notation "θ" => hermitianData.twistIso.hom.app

variable (hermitianLaws : hermitianData.HermitianLaws) (X : Component)

local notation "X̄" => hermitianData.bar.obj X
local notation "X̄̄" => hermitianData.bar.obj (hermitianData.bar.obj X)
local notation "X̄ᵛ" => hermitianData.reverseArrowOfTime.obj (hermitianData.bar.obj X)
local notation "η" => fun A => eqToHom (Eq.symm (Functor.congr_obj hermitianData.reverseArrowOfTime_sq A))

def dualConjugate (k : X ⟶ X̄̄) : X ⟶ X̄ᵛ :=
  k ≫ (η) X̄̄ ≫ Groupoid.inv ((dualFunctor).map (hermitianData.barRho hermitianLaws X))

def invRhoAtConjugateDual (k : X ⟶ X̄̄) : X ⟶ X̄ᵛ :=
  k ≫ (η) X̄̄ ≫ (dualFunctor).map (eqToHom (Functor.congr_obj hermitianLaws.comm X̄)) ≫ Groupoid.inv (ρ X̄ᵛ)

theorem dualConjugate_eq_invRhoAtConjugateDual (k : X ⟶ X̄̄) :
    hermitianData.dualConjugate hermitianLaws X k = hermitianData.invRhoAtConjugateDual hermitianLaws X k := by
  apply (cancel_mono ((dualFunctor).map (hermitianData.barRho hermitianLaws X))).mp
  rw [dualConjugate, Category.assoc, Category.assoc, Groupoid.inv_comp, Category.comp_id,
    invRhoAtConjugateDual, barRho, (dualFunctor).map_comp, hermitianData.at_rho]
  simp only [Category.assoc, ← Category.assoc (Groupoid.inv (ρ X̄ᵛ)) (ρ X̄ᵛ),
    Groupoid.inv_comp, Category.id_comp, ← (dualFunctor).map_comp, eqToHom_trans, eqToHom_refl,
    (dualFunctor).map_id]
  erw [Category.comp_id]

theorem dualConjugate_iff (k : X ⟶ X̄̄) :
    hermitianData.dualConjugate hermitianLaws X k = ρ X ≫ θ X̄ᵛ ↔ hermitianData.twistOnComponent X = k := by
  rw [← cancel_mono ((dualFunctor).map (hermitianData.barRho hermitianLaws X)), dualConjugate,
    Category.assoc, Category.assoc, Groupoid.inv_comp, Category.comp_id,
    hermitianData.barRho_eq, (dualFunctor).map_comp, hermitianLaws.reverseArrowOfTime_twist]
  erw [Category.assoc (ρ X), ← Category.assoc (θ X̄ᵛ), hermitianLaws.square, Category.id_comp]
  exact eq_comm.trans (hermitianData.twistOnComponent_unique X k)

theorem dualRho_iff (k : X ⟶ X̄̄) :
    hermitianData.dualRho X = ρ X̄ ≫ (dualFunctor).map (Groupoid.inv k) ↔ hermitianData.twistOnComponent X =
      k := by
  rw [hermitianData.dualRho_eq_rhoAtBar_comp_invTwist, rhoAtBar_comp_invTwist, cancel_epi]
  constructor
  · intro h
    have hh := congrArg (dualFunctor).map h
    rw [← Functor.comp_map, ← Functor.comp_map] at hh
    have hi := (show (dualFunctor ⋙ dualFunctor).Faithful by rw [hermitianData.reverseArrowOfTime_sq]; infer_instance).map_injective hh
    have he := congrArg Groupoid.inv hi
    simpa using he
  · rintro rfl
    rfl

theorem barRho_eq_invRhoAtDual_iff (k : X ⟶ X̄̄) :
    hermitianData.barRho hermitianLaws X ≫ (dualFunctor).map (Groupoid.inv k) =
      hermitianData.invRhoAtDual hermitianLaws X ↔ hermitianData.twistOnComponent X = k := by
  rw [← hermitianData.barRho_comp_invTwist_eq_invRhoAtDual hermitianLaws, hermitianData.barRho_comp_invTwist_eq,
    hermitianData.barRho_eq, Category.assoc, cancel_epi, ← hermitianData.dualRho_eq_rhoAtBar_comp_invTwist,
      eq_comm]
  exact hermitianData.dualRho_iff X k

/-- The map k satisfies all four equations of v1 simultaneously
if and only if it equals θ_X followed by X ≅ X̄̄. -/
theorem simultaneous_iff (k : X ⟶ X̄̄) :
    ((ρ X ≫ ρ X̄ᵛ) ≫ eqToHom (hermitianData.doubleRhoTarget hermitianLaws.comm X) = θ X ≫ k ∧
     hermitianData.barRho hermitianLaws X ≫ (dualFunctor).map (Groupoid.inv k) =
       hermitianData.invRhoAtDual hermitianLaws X ∧
     hermitianData.dualRho X = ρ X̄ ≫ (dualFunctor).map (Groupoid.inv k) ∧
     hermitianData.dualConjugate hermitianLaws X k = ρ X ≫ θ X̄ᵛ) ↔ hermitianData.twistOnComponent X = k := by
  rw [hermitianData.doubleRho_iff hermitianLaws, hermitianData.barRho_eq_invRhoAtDual_iff hermitianLaws,
    hermitianData.dualRho_iff, hermitianData.dualConjugate_iff hermitianLaws]
  simp

theorem twistOnComponent_eq_bar_sq_iff :
    hermitianData.twistOnComponent X = eqToHom (Functor.congr_obj hermitianData.bar_sq X).symm ↔ θ X = 𝟙 X := by
  rw [twistOnComponent]
  constructor
  · intro he
    apply (cancel_mono (eqToHom (Functor.congr_obj hermitianData.bar_sq X).symm)).mp
    erw [he, Category.id_comp]
  · intro he
    erw [he, Category.id_comp]

end Wormholes.Spatial.Boundary.HermitianData
