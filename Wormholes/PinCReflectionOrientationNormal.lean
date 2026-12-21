module

public import Wormholes.PinCCoverRhoIdentities
public import Wormholes.PinCCylinderReflection
public import Wormholes.PinCCollarDuality

/-!
# Reversing the orientation and the normal in the lifted reflection

Reversing both gives the inverse reflection. Reversing just one
inserts the twist. These equalities hold on the bundle over the
whole collar, before passing to germs at t = 0.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.Collar

universe r l u v m j a

variable {V : Type r} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V] {DetLine : Type l} [NormedAddCommGroup DetLine]
  [InnerProductSpace ℝ DetLine] {b : ℝ}

attribute [instance] normedE spaceE normedA spaceA topologyH topologyM charted

variable (unitVector : DetLine) (he : ‖unitVector‖ = 1) (hL : Module.finrank ℝ DetLine = 1)
  (X : Collar.{r,l,u,v,m,j,a} V DetLine b)

local notation "R" => reflect unitVector he hL X

theorem reflect_involutive (x : X.Total) : R (R x) = x :=
  X.tube.reflect_square X.base X.hb unitVector he hL X.unitDet X.unitNormal x

theorem reflect_symm : (R).symm = R := by
  apply Homeomorph.ext
  intro x
  apply (R).injective
  rw [Homeomorph.apply_symm_apply, reflect_involutive]

theorem reflect_twist (x : X.Total) : R ((twist X).map x) = (twist X).map (R x) :=
  (reflect_natural unitVector he hL (twist X) x).symm

theorem reflect_both (x : X.Total) : reflect unitVector he hL X.conjugateDual x = R x := by
  have h := X.tube.reflect_both_eq_id X.base X.hb unitVector he hL X.unitDet X.unitNormal
    (X.tube.reflect X.base X.hb unitVector he hL X.unitDet X.unitNormal x)
  rw [TimeDependentCoframes.reflect_square] at h
  exact h

theorem reflect_withOppositeOrientation (x : X.Total) :
    reflect unitVector he hL X.withOppositeOrientation x = (twist X).map (R x) := by
  have h := X.tube.reflect_conjugate_eq_deck X.base X.hb unitVector he hL X.unitDet X.unitNormal
    (X.tube.reflect X.base X.hb unitVector he hL X.unitDet X.unitNormal x)
  rw [TimeDependentCoframes.reflect_square] at h
  rw [twist_apply]
  exact h

theorem reflect_withOppositeNormal (x : X.Total) :
    reflect unitVector he hL X.withOppositeNormal x = (twist X).map (R x) := by
  have h := X.tube.reflect_both_eq_id X.base X.hb unitVector he hL X.unitDet.opposite X.unitNormal
    (X.tube.reflect X.base X.hb unitVector he hL X.unitDet.opposite X.unitNormal x)
  rw [UnitDetSection.opposite_twice, TimeDependentCoframes.reflect_square] at h
  exact h.trans (reflect_withOppositeOrientation unitVector he hL X x)

end Wormholes.PinPlus.PinC.Collar
