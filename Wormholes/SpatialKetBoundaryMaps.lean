module

public import Wormholes.SpatialKetBoundaryPullback
public import Wormholes.SpatialGluingAndUnion
public import Wormholes.SpatialBraTwist

/-!
# Precomposing the incoming boundary identification with ρ_A⁻¹

After forgetting the arrow of time this gives the Ā component of
|N⟩_Bord. We compute the corresponding component of the bra bordism
in (3.33) by including θ_{Ā}.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Outward

open Filter
open scoped Topology

open CategoryTheory
open Wormholes.Spatial.Boundary (paired pair_id pair_comp)
universe w u v e h
variable {Component : Type u} [Groupoid.{v} Component] {E : Type e} [Category.{h} E]
  {A B X Y : Boundary.{w} Component} {T U : E}

variable {hermitianData : Boundary.HermitianData Component} {componentFunctor : Component ⥤ E}

open ComponentMaps

namespace ForgetArrowOfTime

variable (forgetArrow : ForgetArrowOfTime hermitianData componentFunctor)

local notation "conjugateBoundary" => Functor.obj (Boundary.map hermitianData.bar)
local notation "ρ" => hermitianData.rhoAt rfl
local notation "θ" => Boundary.twist hermitianData.twistIso

/-- Precomposition by ρ_A⁻¹ gives maps from Ā^∨. Forgetting the
arrow of time identifies their domains with the components of Ā. -/
def pullRhoInv (A : Boundary.{w} Component) (T : E) : ComponentMaps componentFunctor A T ≃
    ComponentMaps componentFunctor (conjugateBoundary A) T where
  toFun x := forgetArrow.outgoing (A := conjugateBoundary A) (pull componentFunctor (Groupoid.inv (ρ A)) x)
  invFun y := pull componentFunctor (ρ A) (forgetArrow.incoming y)
  left_inv x := by dsimp only; rw [forgetArrow.in_out, ← pull_comp, Groupoid.comp_inv, pull_id]
  right_inv y := by dsimp only; rw [← pull_comp, Groupoid.inv_comp, pull_id, forgetArrow.out_in]

theorem pullRho_pullRhoInv (x : ComponentMaps componentFunctor A T) :
    pull componentFunctor (ρ A) (forgetArrow.incoming (forgetArrow.pullRhoInv A T x)) = x :=
  (forgetArrow.pullRhoInv A T).symm_apply_apply x

theorem post_pullRhoInv (x : ComponentMaps componentFunctor A T) (f : T ⟶ U) :
    post componentFunctor (forgetArrow.pullRhoInv A T x) f = forgetArrow.pullRhoInv A U (post componentFunctor
      x f) := by
  apply (forgetArrow.pullRhoInv A U).symm.injective
  rw [Equiv.symm_apply_apply]
  change pull componentFunctor (ρ A) (forgetArrow.incoming (post componentFunctor (forgetArrow.pullRhoInv A
    T x) f)) = _
  rw [← forgetArrow.post_incoming, ← post_pull, forgetArrow.pullRho_pullRhoInv]

theorem pull_invDualRho_pullRhoInv (x : ComponentMaps componentFunctor A T) :
    pull componentFunctor (invDualRho hermitianData A) (forgetArrow.pullRhoInv A T x) =
      forgetArrow.incoming x := by
  rw [forgetArrow.pull_invDualRho, forgetArrow.pullRho_pullRhoInv]

theorem pull_bra_pullRhoInv (hermitianLaws : hermitianData.HermitianLaws)
    (x : ComponentMaps componentFunctor A T) :
    pull componentFunctor (ρ A ≫ θ (hermitianData.dual (conjugateBoundary A)))
      (forgetArrow.incoming (pull componentFunctor (θ (conjugateBoundary A)) (forgetArrow.pullRhoInv A T x))) =
        x := by
  have ht : hermitianData.inverseDualIso (θ (conjugateBoundary A)) = θ (hermitianData.dual (conjugateBoundary
    A)) := (hermitianData.family_laws hermitianLaws).reverseArrowOfTime_twist _
  have hs : θ (hermitianData.dual (conjugateBoundary A)) ≫ θ (hermitianData.dual (conjugateBoundary A)) =
    𝟙 (hermitianData.dual (conjugateBoundary A)) := (hermitianData.family_laws hermitianLaws).square _
  rw [incoming_natural, ht, ← pull_comp, Category.assoc, hs, Category.comp_id, forgetArrow.pullRho_pullRhoInv]

end ForgetArrowOfTime

end Wormholes.Spatial.Germ.Outward
