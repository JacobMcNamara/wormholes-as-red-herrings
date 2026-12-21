module

public import Wormholes.PinCCollarTwist

/-!
# The identity and the twist for a coupled Pinᶜ bundle

The lifts of the reflections represent ρ_B, ρ_{B̄} and ρ_{B̄^∨}.
On the bundle, ρ_{B̄^∨} ∘ ρ_B is the identity and
(ρ_{B̄}^∨)⁻¹ ∘ ρ_B is the twist θ_B. The latter is represented
by a full rotation of the frame.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.Collar

open Filter
open scoped Topology

open CategoryTheory Wormholes.Spatial.Germ
open TimeDependentCoframes

universe r l u v m j a

variable {V : Type r} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V] {L : Type l} [NormedAddCommGroup L]
  [InnerProductSpace ℝ L] {b : ℝ}

attribute [instance] normedE spaceE normedA spaceA topologyH topologyM charted

variable {X Y Z W : Collar.{r,l,u,v,m,j,a} V L b}


variable (unitVector : L) (he : ‖unitVector‖ = 1) (hL : Module.finrank ℝ L = 1)

def rhoOnConjugate (X : Collar V L b) : OrientedCoverWithNormal.Hermitian (coverWithNormal unitVector
    X).conjugate :=
  Wormholes.PinPlus.PinC.rhoOnConjugate X.tube.fixed.slice X.tube.isOpen X.base X.hb
    X.tube.fixed.sliceContinuous unitVector he hL X.unitDet X.unitNormal

def rhoOnConjugateDual (X : Collar V L b) : OrientedCoverWithNormal.Hermitian (coverWithNormal unitVector
    X).conjugate.reversed :=
  Wormholes.PinPlus.PinC.rhoOnConjugateDual X.tube.fixed.slice X.tube.isOpen X.base X.hb
    X.tube.fixed.sliceContinuous unitVector he hL X.unitDet X.unitNormal

theorem rhoOnConjugate_lift (X : Collar V L b) :
    X.tube.HasReflectionLift X.base X.hb unitVector X.unitDet.opposite X.unitNormal (rhoOnConjugate unitVector
      he hL X).germ.top :=
  (X.tube.hasReflectionLift_iff X.base X.hb unitVector he hL X.unitDet.opposite X.unitNormal
    X.symmetry X.timeNormal _).mpr (rhoOnConjugate_top X.tube.fixed.slice X.tube.isOpen
      X.base X.hb X.tube.fixed.sliceContinuous unitVector he hL X.unitDet X.unitNormal)

theorem rhoOnConjugateDual_lift (X : Collar V L b) :
    X.tube.HasReflectionLift X.base X.hb unitVector X.unitDet.opposite X.unitNormal.opposite
      (rhoOnConjugateDual unitVector he hL X).germ.top :=
  (X.tube.hasReflectionLift_iff X.base X.hb unitVector he hL X.unitDet.opposite X.unitNormal.opposite
    X.symmetry (X.tube.timeNormal_opposite X.unitNormal X.timeNormal) _).mpr
    (rhoOnConjugateDual_top X.tube.fixed.slice X.tube.isOpen
      X.base X.hb X.tube.fixed.sliceContinuous unitVector he hL X.unitDet X.unitNormal)

theorem doubleRho_eq_id (X : Collar V L b) :
    OrientedCoverWithNormal.comparison (rho unitVector he hL X) (rhoOnConjugateDual unitVector he hL X) =
      (coverWithNormal unitVector X).doubleConjugation :=
  doubleRho_eq_doubleConjugation X.tube.fixed.slice X.tube.isOpen X.base X.hb X.tube.fixed.sliceContinuous
    unitVector he hL X.unitDet X.unitNormal

theorem inverseDualCompRho_eq_inducedCoverMap_twist (X : Collar V L b) :
    OrientedCoverWithNormal.comparison (rho unitVector he hL X) ((OrientedCoverWithNormal.reverseArrowOfTime
      V).map (rhoOnConjugate unitVector he hL X)) =
      inducedCoverMap unitVector (twist X) ≫ (coverWithNormal unitVector X).doubleConjugation := by
  rw [inducedCoverMap_twist]
  exact inverseDualCompRho_eq_twist X.tube.fixed.slice X.tube.isOpen X.base X.hb
    X.tube.fixed.sliceContinuous unitVector he hL X.unitDet X.unitNormal

theorem inverseDualCompRho_eq_comp_doubleRho_iff (X : Collar V L b) (p : X ⟶ X) :
    OrientedCoverWithNormal.comparison (rho unitVector he hL X) ((OrientedCoverWithNormal.reverseArrowOfTime
      V).map (rhoOnConjugate unitVector he hL X)) =
      inducedCoverMap unitVector p ≫ OrientedCoverWithNormal.comparison (rho unitVector he hL X)
        (rhoOnConjugateDual unitVector he hL X) ↔ p = twist X := by
  rw [inverseDualCompRho_eq_inducedCoverMap_twist, doubleRho_eq_id, cancel_mono,
    (inducedCoverMap_injective unitVector).eq_iff, eq_comm]

end Wormholes.PinPlus.PinC.Collar
