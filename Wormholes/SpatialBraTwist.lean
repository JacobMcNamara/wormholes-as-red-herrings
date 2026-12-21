module

public import Wormholes.SpatialOutwardDagger

/-!
# The twist θ_{Ā} in the bra bordism

Use (ρ_{B̄}^∨)⁻¹ ∘ ρ_B = θ_B in the Pin⁺ convention, then
apply the result to the component Ā of the bra bordism (3.33).
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory

universe w u v
variable {Component : Type u} [Groupoid.{v} Component] (hermitianData : Boundary.HermitianData Component)
  (hermitianLaws : hermitianData.HermitianLaws)

include hermitianLaws in
private theorem bar_sq_dualRho (X : Component) :
    eqToHom (Functor.congr_obj hermitianData.bar_sq X).symm ≫ hermitianData.dualRho (hermitianData.bar.obj X) =
      hermitianData.rho.hom.app X ≫ hermitianData.twistIso.hom.app (hermitianData.reverseArrowOfTime.obj
        (hermitianData.bar.obj X)) := by
  have hn : hermitianData.twistOnComponent X ≫ hermitianData.rho.hom.app (hermitianData.bar.obj
    (hermitianData.bar.obj X)) =
      hermitianData.rho.hom.app X ≫ hermitianData.reverseArrowOfTime.map (hermitianData.bar.map
        (hermitianData.twistOnComponent X)) :=
    hermitianData.rho.hom.naturality (hermitianData.twistOnComponent X)
  erw [← hermitianData.twist_twistOnComponent hermitianLaws, hermitianData.dualRho_eq_rhoAtBar_comp_invTwist,
    Boundary.HermitianData.rhoAtBar_comp_invTwist, Category.assoc,
    ← Category.assoc (hermitianData.twistOnComponent X), hn, hermitianData.twistOnComponent_coherent
      hermitianLaws, Category.assoc,
    ← hermitianData.reverseArrowOfTime.map_comp, Groupoid.comp_inv, hermitianData.reverseArrowOfTime.map_id,
      Category.comp_id]
  exact (hermitianData.twistIso.hom.naturality (hermitianData.rho.hom.app X)).symm

private theorem bra_dualRho_twist (X : Component) (f : hermitianData.reverseArrowOfTime.obj X ⟶
    hermitianData.bar.obj X)
    (hf : f ≫ hermitianData.dualRho X = 𝟙 (hermitianData.reverseArrowOfTime.obj X)) :
    Groupoid.inv (hermitianData.invRho hermitianLaws X) ≫ hermitianData.bar.map f ≫ hermitianData.dualRho
      (hermitianData.bar.obj X) =
      hermitianData.rho.hom.app X ≫ hermitianData.twistIso.hom.app (hermitianData.reverseArrowOfTime.obj
        (hermitianData.bar.obj X)) := by
  rw [← bar_sq_dualRho hermitianData hermitianLaws, ← Category.assoc, cancel_mono]
  apply (cancel_mono (eqToHom (Functor.congr_obj hermitianData.bar_sq X))).mp
  erw [eqToHom_trans, eqToHom_refl, ← hermitianData.dualRho_cancel hermitianLaws, Category.assoc,
    ← Category.assoc (hermitianData.bar.map f), ← hermitianData.bar.map_comp, hf, hermitianData.bar.map_id,
    Category.id_comp, Groupoid.inv_comp]

variable (A : Boundary.{w} Component)
local notation "conjugationFunctor" => Boundary.map hermitianData.bar

theorem bra_twist :
    Groupoid.inv (hermitianData.onFamily.invRho (hermitianData.family_laws hermitianLaws) A) ≫
      (conjugationFunctor).map (invDualRho hermitianData A) ≫
      hermitianData.onFamily.dualRho ((conjugationFunctor).obj A) = hermitianData.rhoAt rfl A ≫
        Boundary.twist hermitianData.twistIso (hermitianData.dual ((conjugationFunctor).obj A)) := by
  rw [rho_family]
  exact bra_dualRho_twist hermitianData.onFamily (hermitianData.family_laws hermitianLaws) A
    (invDualRho hermitianData A) (invDualRho_dualRho hermitianData A)

end Wormholes.Spatial.Germ.Outward
