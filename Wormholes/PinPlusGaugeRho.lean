module

public import Wormholes.PinPlusGaugeCollar

/-!
# The identity and the twist in the presence of an independent covering

The separate gauge field is allowed to have nonidentity deck changes.
Both geometric composites restrict to the identity on this field.
The spin deck change still distinguishes the two composites.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.GaugeCollar

open Filter
open scoped Topology

open CategoryTheory
open Wormholes.Spatial.Germ
open Wormholes.Spatial.Germ.Cylinder

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V]
  (c : GaugeCollar V)

local notation "reflectionArrow" => Arrow.mk (reflection c.piece.Base)
local notation "gaugeGermMap" => gaugeGerm c.cover

def doubleRho : c.label ⟶ c.label.conjugate.conjugate :=
  FrameAndGaugeCovers.comparison c.rho c.rhoOnConjugateDual

def inverseDualCompRho : c.label ⟶ c.label.conjugate.conjugate :=
  FrameAndGaugeCovers.comparison c.rho ((FrameAndGaugeCovers.reverseArrowOfTime V).map c.rhoOnConjugate)

theorem doubleRho_eq_doubleConjugation : c.doubleRho = c.label.doubleConjugation := by
  unfold doubleRho
  apply FrameAndGaugeCovers.Change.ext
  · erw [FrameAndGaugeCovers.comparison_frame, FrameAndGaugeCovers.doubleConjugation_frame]
    exact c.piece.atlas.doubleRho_eq_doubleConjugation c.piece.ho c.piece.base c.piece.hb
      c.piece.unitVector c.piece.hd c.piece.hL c.piece.unitDet c.piece.unitNormal
  · erw [FrameAndGaugeCovers.comparison_space, FrameAndGaugeCovers.doubleConjugation_space]
    exact reflection_square _
  · erw [FrameAndGaugeCovers.comparison_gauge, FrameAndGaugeCovers.doubleConjugation_gauge]
    exact gaugeGerm_square c.cover

theorem inverseDualCompRho_eq_twist : c.inverseDualCompRho = c.label.interchange ≫
    c.label.doubleConjugation := by
  unfold inverseDualCompRho
  apply FrameAndGaugeCovers.Change.ext
  · erw [FrameAndGaugeCovers.comparison_frame]
    change _ = c.label.frame.interchange ≫ c.label.doubleConjugation.frame
    erw [FrameAndGaugeCovers.doubleConjugation_frame]
    exact c.piece.atlas.inverseDualCompRho_eq_twist c.piece.ho c.piece.base c.piece.hb
      c.piece.unitVector c.piece.hd c.piece.hL c.piece.unitDet c.piece.unitNormal
  · erw [FrameAndGaugeCovers.comparison_space]
    change (reflectionArrow).trans (reflectionArrow) = (Arrow.refl _).trans c.label.doubleConjugation.space
    erw [Arrow.refl_trans, FrameAndGaugeCovers.doubleConjugation_space]
    exact reflection_square _
  · erw [FrameAndGaugeCovers.comparison_gauge]
    change (gaugeGermMap).trans (gaugeGermMap) = (Arrow.refl _).trans c.label.doubleConjugation.gauge
    erw [Arrow.refl_trans, FrameAndGaugeCovers.doubleConjugation_gauge]
    exact gaugeGerm_square c.cover

theorem comparisons_ne (h : Nonempty c.piece.Base) : c.doubleRho ≠ c.inverseDualCompRho := by
  let : Nonempty c.label.frame.cover.total.slice := c.piece.slice_nonempty h
  rw [doubleRho_eq_doubleConjugation, inverseDualCompRho_eq_twist]
  exact FrameAndGaugeCovers.doubleConjugation_ne_deck

theorem comparison_ratio : c.doubleRho = c.label.interchange ≫ c.inverseDualCompRho := by
  rw [doubleRho_eq_doubleConjugation, inverseDualCompRho_eq_twist, ← Category.assoc,
    FrameAndGaugeCovers.interchange_square, Category.id_comp]

theorem conjugate_dual_rho_eq_id :
    FrameAndGaugeCovers.comparison c.rho
      ((FrameAndGaugeCovers.reverseArrowOfTime V).map ((FrameAndGaugeCovers.bar V).map c.rho)) =
        c.label.doubleConjugation := by
  erw [c.reverseArrowOfTime_bar_rho]
  exact c.doubleRho_eq_doubleConjugation

end Wormholes.PinPlus.GaugeCollar
