module

public import Wormholes.SpatialForgetArrowOfTime
public import Wormholes.SpatialKetBordism
public import Wormholes.SpatialBoundaryPointwise

/-!
# Pullback by (ρ_A^∨)⁻¹ in (3.31)

Forgetting the arrow of time identifies maps from a spatial
manifold with maps from its dual. Use this identification twice
to compute the pullback from the Ā component of the ket bordism.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward.ForgetArrowOfTime

open CategoryTheory ComponentMaps
open Boundary (pointwise pointwise_eqToHom)

universe w u v e h

variable {Component : Type u} [Groupoid.{v} Component] {E : Type e} [Category.{h} E]
  {A : Boundary.{w} Component} {T : E} {hermitianData : Boundary.HermitianData Component} {componentFunctor :
    Component ⥤ E}
  (forgetArrow : ForgetArrowOfTime hermitianData componentFunctor)

theorem incoming_twice (x : ComponentMaps componentFunctor A T) :
    forgetArrow.incoming (forgetArrow.incoming x) = pull componentFunctor (eqToHom (hermitianData.dual_sq
      A)) x := by
  let X := A.piece
  let Y := fun i => hermitianData.reverseArrowOfTime.obj (hermitianData.reverseArrowOfTime.obj (X i))
  have he : (show hermitianData.dual (hermitianData.dual A) ⟶ A from
      pointwise Y X (fun i => eqToHom (Functor.congr_obj hermitianData.reverseArrowOfTime_sq (X i)))) =
      eqToHom (hermitianData.dual_sq A) :=
    pointwise_eqToHom Y X (fun i => Functor.congr_obj hermitianData.reverseArrowOfTime_sq (X i))
  rw [← he]
  funext i
  exact (Category.assoc _ _ (x i)).symm.trans
    (congrArg (fun f => f ≫ x i) (forgetArrow.twice (X i)))

theorem pull_invDualRho (x : ComponentMaps componentFunctor ((Boundary.map hermitianData.bar).obj A) T) :
    pull componentFunctor (invDualRho hermitianData A) x = forgetArrow.incoming (pull componentFunctor
      (hermitianData.rhoAt rfl A) (forgetArrow.incoming x)) := by
  rw [invDualRho, pull_comp, incoming_natural, incoming_twice]

end Wormholes.Spatial.Germ.Outward.ForgetArrowOfTime
