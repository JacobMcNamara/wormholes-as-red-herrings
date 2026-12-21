module

public import Wormholes.SpatialHermitianConjugate
public import Wormholes.SpatialBoundaryMonoidal

/-!
# Hermitian structures and θ on finite disjoint unions

Take the componentwise isomorphisms and the induced functors acting
on every relabeling. The two composite laws follow from the pointwise
calculations. In particular, composing ρ_A with (ρ_{Ā}^∨)⁻¹ gives
the twist θ_A on each component.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Boundary.HermitianData

open CategoryTheory

universe w u v

variable {Component : Type u} [Groupoid.{v} Component] (hermitianData : HermitianData Component)

def onFamily : HermitianData (Boundary.{w} Component) where
  bar := map hermitianData.bar
  reverseArrowOfTime := map hermitianData.reverseArrowOfTime
  twistIso := NatIso.ofComponents (fun A => asIso (show A ⟶ A from twist hermitianData.twistIso A))
    (fun f => twist_natural hermitianData.twistIso f)
  rho := NatIso.ofComponents (fun A => asIso (rhoFamily hermitianData.bar hermitianData.reverseArrowOfTime
    hermitianData.rho A))
    (fun f => rhoFamily_natural hermitianData.bar hermitianData.reverseArrowOfTime hermitianData.rho f)
  bar_sq := map_involutive hermitianData.bar hermitianData.bar_sq
  reverseArrowOfTime_sq := map_involutive hermitianData.reverseArrowOfTime hermitianData.reverseArrowOfTime_sq
  inverseDualCompRho_eq_twist := rhoFamily_dual hermitianData.bar hermitianData.reverseArrowOfTime
    hermitianData.twistIso hermitianData.rho hermitianData.bar_sq hermitianData.reverseArrowOfTime_sq
    hermitianData.inverseDualCompRho_eq_twist

theorem onFamily_twist (A : Boundary.{w} Component) :
    hermitianData.onFamily.twistIso.hom.app A = twist hermitianData.twistIso A := rfl

theorem onFamily_rho (A : Boundary.{w} Component) :
    hermitianData.onFamily.rho.hom.app A = rhoFamily hermitianData.bar hermitianData.reverseArrowOfTime
      hermitianData.rho A := rfl

theorem onFamily_twistOnComponent (A : Boundary.{w} Component) :
    hermitianData.onFamily.twistOnComponent A = hermitianData.twistAt rfl A :=
  (hermitianData.twistAt_eq rfl A).symm

theorem family_laws (hermitianLaws : hermitianData.HermitianLaws) :
    hermitianData.onFamily.{w}.HermitianLaws where
  comm := map_commute hermitianData.bar hermitianData.reverseArrowOfTime hermitianLaws.comm
  doubleRho_id A := by
    have hr (D : Boundary.{w} Component) : hermitianData.rhoAt rfl D = rhoFamily hermitianData.bar
      hermitianData.reverseArrowOfTime hermitianData.rho D :=
      Category.comp_id _
    have h := hermitianData.doubleRho_eq_id rfl hermitianLaws.comm hermitianLaws.doubleRho_id A
    rw [doubleRho, hr, hr] at h
    exact h
  square A := twist_invol hermitianData.twistIso (fun X => Iso.ext (hermitianLaws.square X)) A
  reverseArrowOfTime_twist A := map_twist hermitianData.reverseArrowOfTime hermitianData.twistIso hermitianData.twistIso
    (fun X => Iso.ext (hermitianLaws.reverseArrowOfTime_twist X)) A
  bar_twist A := map_twist hermitianData.bar hermitianData.twistIso hermitianData.twistIso (fun X =>
    Iso.ext (hermitianLaws.bar_twist X)) A

end Wormholes.Spatial.Boundary.HermitianData
