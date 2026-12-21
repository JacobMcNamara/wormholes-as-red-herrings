module

public import Wormholes.GermGaugeDuality
public import Wormholes.PinPlusBoundaryRho

/-!
# Compositions of reflections for an auxiliary bundle pulled back from a slice

In cylinder coordinates its projection takes `(t,e)` to `(t,p e)`.
The lift `(t,e) ↦ (-t,e)` leaves the entire spatial bundle point unchanged.
The proof uses only continuity of the auxiliary projection.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.StaticBundle

open CategoryTheory
open Wormholes.Spatial.Germ
open Wormholes.Spatial.Germ.Cylinder

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V] (collar : ProductCollar V)
  {E : Type*} [TopologicalSpace E] (p : E → collar.Base) (hp : Continuous p)

local notation "R" => Arrow.mk (reflection collar.Base)
local notation "reflectionArrow" => Arrow.mk (reflection E)

omit [Nontrivial V] in
theorem reflection_lifts : (reflectionArrow).Lifts (projection p hp) (projection p hp) (R) := by
  rw [← reflected_refl, ← reflected_refl]
  exact reflected_lifts _ _ _ _ _ _ (fun _ => rfl)

def label : FrameAndGaugeCovers V where
  frame := collar.orientedCover
  space := { space := ℝ × collar.Base, slice := zero collar.Base }
  gauge := { space := ℝ × E, slice := zero E }
  frameProj := collar.atlas.baseProjection collar.ho collar.base collar.hb
  gaugeProj := projection p hp

local notation "X" => label collar p hp

def rho : FrameAndGaugeCovers.Hermitian (X) where
  frame := collar.rhoOnCover
  space := R
  gauge := reflectionArrow
  frameLift := collar.atlas.frameGerm_lifts collar.ho collar.base collar.hb collar.unitNormal
  gaugeLift := reflection_lifts collar p hp

theorem conjugate_frame :
    collar.rhoOnConjugate.germ.down = collar.rhoOnCover.germ.down := by
  have h := collar.atlas.rhoOnConjugate_eq collar.ho collar.base collar.hb collar.unitVector collar.hd
    collar.hL collar.unitDet collar.unitNormal
  have he := congrArg (fun f : OrientedCoverWithNormal.Hermitian collar.orientedCover.conjugate =>
    f.germ.down) h.symm
  exact he.trans (Arrow.trans_refl collar.rhoOnCover.germ.down)

theorem both_frame :
    collar.rhoOnConjugateDual.germ.down = collar.rhoOnCover.germ.down := by
  have h := collar.atlas.rhoOnConjugateDual_eq collar.ho collar.base collar.hb collar.unitVector collar.hd
    collar.hL collar.unitDet collar.unitNormal
  exact congrArg (fun f : OrientedCoverWithNormal.Hermitian collar.orientedCover.conjugate.reversed =>
    f.germ.down) h.symm

/-- The Hermitian structure ρ_{B̄} on B̄. In `bar_rho` the conjugate
of ρ_B differs from this by the deck transformation. -/
def rhoOnConjugate : FrameAndGaugeCovers.Hermitian (X).conjugate where
  frame := collar.rhoOnConjugate
  space := R
  gauge := reflectionArrow
  frameLift := by
    erw [conjugate_frame collar]
    exact (rho collar p hp).frameLift
  gaugeLift := reflection_lifts collar p hp

/-- The Hermitian structure ρ_{B̄^∨} on the conjugate dual. -/
def rhoOnConjugateDual : FrameAndGaugeCovers.Hermitian (X).conjugate.reversed where
  frame := collar.rhoOnConjugateDual
  space := R
  gauge := reflectionArrow
  frameLift := by
    erw [both_frame collar]
    exact (rho collar p hp).frameLift
  gaugeLift := reflection_lifts collar p hp

theorem bar_rho :
    (FrameAndGaugeCovers.bar V).map (rho collar p hp) ≫
      (X).conjugate.conjugate.reversed.interchange = rhoOnConjugate collar p hp :=
  FrameAndGaugeCovers.Change.ext
    (collar.atlas.rhoOnConjugate_eq collar.ho collar.base collar.hb collar.unitVector collar.hd collar.hL
      collar.unitDet collar.unitNormal)
    (Arrow.trans_refl (R)) (Arrow.trans_refl (reflectionArrow))

theorem reverseArrowOfTime_bar_rho :
    (FrameAndGaugeCovers.reverseArrowOfTime V).map ((FrameAndGaugeCovers.bar V).map (rho collar p hp)) =
      rhoOnConjugateDual collar p hp :=
  FrameAndGaugeCovers.Change.ext
    (collar.atlas.rhoOnConjugateDual_eq collar.ho collar.base collar.hb collar.unitVector collar.hd collar.hL
      collar.unitDet collar.unitNormal) rfl rfl

def doubleRho : X ⟶ (X).conjugate.conjugate :=
  FrameAndGaugeCovers.comparison (rho collar p hp) (rhoOnConjugateDual collar p hp)

def inverseDualCompRho : X ⟶ (X).conjugate.conjugate :=
  FrameAndGaugeCovers.comparison (rho collar p hp) ((FrameAndGaugeCovers.reverseArrowOfTime V).map
    (rhoOnConjugate collar p hp))

theorem doubleRho_eq_doubleConjugation : doubleRho collar p hp = (X).doubleConjugation := by
  unfold doubleRho
  apply FrameAndGaugeCovers.Change.ext
  · erw [FrameAndGaugeCovers.comparison_frame, FrameAndGaugeCovers.doubleConjugation_frame]
    exact collar.atlas.doubleRho_eq_doubleConjugation collar.ho collar.base collar.hb collar.unitVector
      collar.hd collar.hL collar.unitDet collar.unitNormal
  · erw [FrameAndGaugeCovers.comparison_space, FrameAndGaugeCovers.doubleConjugation_space]
    exact reflection_square _
  · erw [FrameAndGaugeCovers.comparison_gauge, FrameAndGaugeCovers.doubleConjugation_gauge]
    exact reflection_square _

theorem inverseDualCompRho_eq_twist : inverseDualCompRho collar p hp = (X).interchange ≫
    (X).doubleConjugation := by
  unfold inverseDualCompRho
  apply FrameAndGaugeCovers.Change.ext
  · erw [FrameAndGaugeCovers.comparison_frame]
    change _ = (X).frame.interchange ≫ (X).doubleConjugation.frame
    erw [FrameAndGaugeCovers.doubleConjugation_frame]
    exact collar.atlas.inverseDualCompRho_eq_twist collar.ho collar.base collar.hb collar.unitVector collar.hd
      collar.hL collar.unitDet collar.unitNormal
  · erw [FrameAndGaugeCovers.comparison_space]
    change (R).trans (R) = (Arrow.refl _).trans (X).doubleConjugation.space
    erw [Arrow.refl_trans, FrameAndGaugeCovers.doubleConjugation_space]
    exact reflection_square _
  · erw [FrameAndGaugeCovers.comparison_gauge]
    change (reflectionArrow).trans (reflectionArrow) = (Arrow.refl _).trans (X).doubleConjugation.gauge
    erw [Arrow.refl_trans, FrameAndGaugeCovers.doubleConjugation_gauge]
    exact reflection_square _

theorem comparisons_ne (h : Nonempty collar.Base) : doubleRho collar p hp ≠ inverseDualCompRho collar p hp := by
  let : Nonempty (X).frame.cover.total.slice := collar.slice_nonempty h
  rw [doubleRho_eq_doubleConjugation, inverseDualCompRho_eq_twist]
  exact FrameAndGaugeCovers.doubleConjugation_ne_deck

theorem comparison_ratio : doubleRho collar p hp = (X).interchange ≫ inverseDualCompRho collar p hp := by
  rw [doubleRho_eq_doubleConjugation, inverseDualCompRho_eq_twist, ← Category.assoc,
    FrameAndGaugeCovers.interchange_square, Category.id_comp]

theorem conjugate_dual_rho_eq_id :
    FrameAndGaugeCovers.comparison (rho collar p hp)
      ((FrameAndGaugeCovers.reverseArrowOfTime V).map ((FrameAndGaugeCovers.bar V).map (rho collar p hp))) =
        (X).doubleConjugation := by
  erw [reverseArrowOfTime_bar_rho]
  exact doubleRho_eq_doubleConjugation collar p hp

end Wormholes.PinPlus.StaticBundle
