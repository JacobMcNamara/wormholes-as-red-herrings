module

public import Wormholes.PinCCollarIsoCoverMap

/-!
# The lifts of ρ_B, ρ_{B̄} and ρ_{B̄^∨}

The reflection is a map of collars with time-dependent coframes. The
induced isomorphism of covers has target the cover with the opposite
orientation and normal. Equalities of the labels identify the source
and target of each lift. The lifting conditions themselves are stated
on the original germs.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.CollarWithReflections

open CategoryTheory Wormholes.Spatial.Germ
open Collar

universe r l u v m j a

variable {V : Type r} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V] {L : Type l} [NormedAddCommGroup L]
  [InnerProductSpace ℝ L] {b : ℝ}

attribute [instance] Collar.normedE Collar.spaceE Collar.normedA
  Collar.spaceA Collar.topologyH Collar.topologyM Collar.charted

variable {d : Axis L} (A : CollarWithReflections.{r,l,u,v,m,j,a} V b d)

theorem inducedCoverMap_rho : inducedCoverMap (hermitian A) = inducedCoverReflection d A.collar := by
  have h := inducedCoverReflection_comp_top d (X := A.collar) (Y := A.collar.conjugateDual)
    (𝟙 A.collar.conjugateDual)
  have hi : Collar.inducedCoverMap d.vec (𝟙 A.collar.conjugateDual) =
    𝟙 (coverWithNormal d.vec A.collar.conjugateDual) :=
    (Collar.toOrientedCover d.vec).map_id A.collar.conjugateDual
  erw [hi, Category.comp_id] at h
  exact OrientedCoverWithNormal.Change.ext ((inducedCoverMap_top (hermitian A)).trans h.symm)

/-- Identify the target with the cover of B̄^∨. -/
def inducedRho : OrientedCoverWithNormal.Hermitian (underlyingCoverWithNormal A) :=
  inducedCoverMap (hermitian A) ≫ eqToHom (coverWithNormal_conjugateDual d.vec d.unit d.rank A.collar)

def inducedRhoOnConjugate : OrientedCoverWithNormal.Hermitian (underlyingCoverWithNormal A).conjugate :=
  OrientedCoverWithNormal.reindex (coverWithNormal_conjugate d.vec d.unit d.rank A.collar).symm
    (inducedRho A.conjugate)

def inducedRhoOnConjugateDual : OrientedCoverWithNormal.Hermitian (underlyingCoverWithNormal
    A).conjugate.reversed :=
  OrientedCoverWithNormal.reindex (coverWithNormal_conjugateDual d.vec d.unit d.rank A.collar).symm
    (inducedRho A.conjugate.reversed)

theorem inducedRho_eq : inducedRho A = Collar.rho d.vec d.unit d.rank A.collar := by
  unfold inducedRho
  rw [inducedCoverMap_rho]
  unfold inducedCoverReflection
  erw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

theorem inducedRhoOnConjugate_eq : inducedRhoOnConjugate A = Collar.rhoOnConjugate d.vec d.unit d.rank
    A.collar := by
  rw [inducedRhoOnConjugate, inducedRho_eq]
  rfl

theorem inducedRhoOnConjugateDual_eq :
    inducedRhoOnConjugateDual A = Collar.rhoOnConjugateDual d.vec d.unit d.rank A.collar := by
  rw [inducedRhoOnConjugateDual, inducedRho_eq]
  rfl

/-- The germ of the map on total spaces underlying ρ_A, in the product coordinates. -/
abbrev hermitianTop : Arrow (Cylinder.zero A.collar.SliceSpace) (Cylinder.zero A.collar.SliceSpace) :=
  (inducedCoverMap (hermitian A)).germ.top

theorem inducedCoverMap_rho_top :
    hermitianTop A = (Collar.rho d.vec d.unit d.rank A.collar).germ.top := by
  rw [hermitianTop, inducedCoverMap_rho]
  exact inducedCoverReflection_top d A.collar

theorem inducedCoverMap_rhoOnConjugate_top :
    (hermitianTop A.conjugate) =
      (Collar.rhoOnConjugate d.vec d.unit d.rank A.collar).germ.top :=
  (inducedCoverMap_rho_top A.conjugate).trans
    (rhoOnConjugate_top A.collar.tube.fixed.slice A.collar.tube.isOpen
      A.collar.base A.collar.hb A.collar.tube.fixed.sliceContinuous
      d.vec d.unit d.rank A.collar.unitDet A.collar.unitNormal).symm

theorem inducedCoverMap_rhoOnConjugateDual_top :
    (hermitianTop A.conjugate.reversed) =
      (Collar.rhoOnConjugateDual d.vec d.unit d.rank A.collar).germ.top :=
  (inducedCoverMap_rho_top A.conjugate.reversed).trans
    (rhoOnConjugateDual_top A.collar.tube.fixed.slice A.collar.tube.isOpen
      A.collar.base A.collar.hb A.collar.tube.fixed.sliceContinuous
      d.vec d.unit d.rank A.collar.unitDet A.collar.unitNormal).symm

theorem inducedCoverMap_rho_lift :
    A.collar.tube.HasReflectionLift A.collar.base A.collar.hb d.vec A.collar.unitDet A.collar.unitNormal
      (hermitianTop A) := by
  rw [inducedCoverMap_rho_top]
  exact rho_lift d.vec d.unit d.rank A.collar

theorem inducedCoverMap_rhoOnConjugate_lift :
    A.collar.tube.HasReflectionLift A.collar.base A.collar.hb d.vec A.collar.unitDet.opposite A.collar.unitNormal
      (hermitianTop A.conjugate) := by
  rw [inducedCoverMap_rhoOnConjugate_top]
  exact rhoOnConjugate_lift d.vec d.unit d.rank A.collar

theorem inducedCoverMap_rhoOnConjugateDual_lift :
    A.collar.tube.HasReflectionLift A.collar.base A.collar.hb d.vec A.collar.unitDet.opposite
      A.collar.unitNormal.opposite (hermitianTop A.conjugate.reversed) := by
  rw [inducedCoverMap_rhoOnConjugateDual_top]
  exact rhoOnConjugateDual_lift d.vec d.unit d.rank A.collar

end Wormholes.PinPlus.PinC.CollarWithReflections
