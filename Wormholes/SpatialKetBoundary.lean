module

public import Wormholes.SpatialKetBordism
public import Wormholes.SpatialOutwardFunctor

/-!
# The isomorphism (ρ_A^∨)⁻¹ on disjoint unions

Equation (3.31) is compatible with forming disjoint unions.
Here we check the identification of the partially dualized
input with the conjugate of each component.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open CategoryTheory
open Boundary (paired map_sum map_involutive_obj rhoFamily)

universe w u v

variable {Component : Type u} [Groupoid.{v} Component] (hermitianData : Boundary.HermitianData Component)
  (A X : Boundary.{w} Component)

local notation "reverseArrowOfTime" => Boundary.map hermitianData.reverseArrowOfTime
local notation "conjugationFunctor" => Boundary.map hermitianData.bar
local notation "ρ" => rhoFamily hermitianData.bar hermitianData.reverseArrowOfTime hermitianData.rho

theorem invDualRho_family :
    invDualRho hermitianData A = (reverseArrowOfTime).map (ρ A) ≫ eqToHom (map_involutive_obj hermitianData.reverseArrowOfTime
      hermitianData.reverseArrowOfTime_sq ((conjugationFunctor).obj A)) := by
  rw [invDualRho, rho_family, hermitianData.onFamily_rho]
  rfl

theorem invDualRho_map_sum :
    invDualRho hermitianData (A.sum X) ≫ eqToHom (map_sum hermitianData.bar A X) =
      eqToHom (map_sum hermitianData.reverseArrowOfTime A X) ≫ paired (invDualRho hermitianData A)
        (invDualRho hermitianData X) := by
  erw [paired, invDualRho_family, invDualRho_family, invDualRho_family, ← Boundary.pair_trans,
    ← Category.assoc (eqToHom _), ← Boundary.map_pair hermitianData.reverseArrowOfTime (ρ A) (ρ X),
    ← Boundary.rhoFamily_pair, Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc, Boundary.pair_eqToHom, eqToHom_map, eqToHom_trans]
  erw [Category.assoc, eqToHom_trans]
  rfl

theorem invDualRho_sum :
    eqToHom (map_sum hermitianData.reverseArrowOfTime A X).symm ≫ invDualRho hermitianData (A.sum X) =
      paired (invDualRho hermitianData A) (invDualRho hermitianData X) ≫ eqToHom (map_sum hermitianData.bar
        A X).symm := by
  apply (cancel_mono (eqToHom (map_sum hermitianData.bar A X))).mp
  erw [Category.assoc, invDualRho_map_sum, ← Category.assoc (eqToHom _), eqToHom_trans,
    eqToHom_refl, Category.id_comp, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rfl

end Wormholes.Spatial.Germ.Outward
