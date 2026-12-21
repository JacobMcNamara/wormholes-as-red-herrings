module

public import Wormholes.GermGaugeDuality
public import Wormholes.GermGaugeLift
public import Wormholes.PinPlusBoundaryRho

/-!
# A Pin⁺ collar with a separate covering space

Use the geometric germ on the frame bundle together with the unique
reflection fixing every lifted point over time zero. Both lie over
one and the same spacetime reflection.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus

open Filter
open scoped Topology

open CategoryTheory
open Wormholes.Spatial.Germ
open Wormholes.Spatial.Germ.Cylinder

universe u v m j l g r

variable {V : Type r} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V]

/-- An independent covering over the spacetime neighborhood.
The covering may have arbitrary monodromy along the spatial slice. -/
structure GaugeCollar (V : Type r) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] where
  piece : ProductCollar.{u,v,m,j,l} V
  total : Type g
  [topology : TopologicalSpace total]
  proj : total → ℝ × piece.Base
  cover : IsCoveringMap proj

namespace GaugeCollar

attribute [instance] topology

variable (c : GaugeCollar V)

local notation "reflectionArrow" => Arrow.mk (reflection c.piece.Base)
local notation "gaugeGermMap" => gaugeGerm c.cover

def label : FrameAndGaugeCovers V where
  frame := c.piece.orientedCover
  space := { space := ℝ × c.piece.Base, slice := zero c.piece.Base }
  gauge := { space := c.total, slice := c.proj ⁻¹' zero c.piece.Base }
  frameProj := c.piece.atlas.baseProjection c.piece.ho c.piece.base c.piece.hb
  gaugeProj := gaugeProjection c.cover

def rho : FrameAndGaugeCovers.Hermitian c.label where
  frame := c.piece.rhoOnCover
  space := reflectionArrow
  gauge := gaugeGermMap
  frameLift := c.piece.atlas.frameGerm_lifts c.piece.ho c.piece.base c.piece.hb c.piece.unitNormal
  gaugeLift := gaugeGerm_lifts c.cover

theorem conjugate_frame :
    c.piece.rhoOnConjugate.germ.down = c.piece.rhoOnCover.germ.down := by
  have h := c.piece.atlas.rhoOnConjugate_eq c.piece.ho c.piece.base c.piece.hb
    c.piece.unitVector c.piece.hd c.piece.hL c.piece.unitDet c.piece.unitNormal
  have he := congrArg (fun f : OrientedCoverWithNormal.Hermitian c.piece.orientedCover.conjugate =>
    f.germ.down) h.symm
  exact he.trans (Arrow.trans_refl c.piece.rhoOnCover.germ.down)

theorem both_frame :
    c.piece.rhoOnConjugateDual.germ.down = c.piece.rhoOnCover.germ.down := by
  have h := c.piece.atlas.rhoOnConjugateDual_eq c.piece.ho c.piece.base c.piece.hb
    c.piece.unitVector c.piece.hd c.piece.hL c.piece.unitDet c.piece.unitNormal
  exact congrArg (fun f : OrientedCoverWithNormal.Hermitian c.piece.orientedCover.conjugate.reversed =>
    f.germ.down) h.symm

/-- The Hermitian structure ρ_{B̄} on B̄. In `bar_rho` the conjugate
of ρ_B differs from this by the deck transformation. -/
def rhoOnConjugate : FrameAndGaugeCovers.Hermitian c.label.conjugate where
  frame := c.piece.rhoOnConjugate
  space := reflectionArrow
  gauge := gaugeGermMap
  frameLift := by
    erw [c.conjugate_frame]
    exact c.rho.frameLift
  gaugeLift := gaugeGerm_lifts c.cover

/-- The Hermitian structure ρ_{B̄^∨} on the conjugate dual. -/
def rhoOnConjugateDual : FrameAndGaugeCovers.Hermitian c.label.conjugate.reversed where
  frame := c.piece.rhoOnConjugateDual
  space := reflectionArrow
  gauge := gaugeGermMap
  frameLift := by
    erw [c.both_frame]
    exact c.rho.frameLift
  gaugeLift := gaugeGerm_lifts c.cover

theorem bar_rho :
    (FrameAndGaugeCovers.bar V).map c.rho ≫
      c.label.conjugate.conjugate.reversed.interchange = c.rhoOnConjugate :=
  FrameAndGaugeCovers.Change.ext
    (c.piece.atlas.rhoOnConjugate_eq c.piece.ho c.piece.base c.piece.hb
      c.piece.unitVector c.piece.hd c.piece.hL c.piece.unitDet c.piece.unitNormal)
    (Arrow.trans_refl (reflectionArrow)) (Arrow.trans_refl (gaugeGermMap))

theorem reverseArrowOfTime_bar_rho :
    (FrameAndGaugeCovers.reverseArrowOfTime V).map ((FrameAndGaugeCovers.bar V).map c.rho) =
      c.rhoOnConjugateDual :=
  FrameAndGaugeCovers.Change.ext
    (c.piece.atlas.rhoOnConjugateDual_eq c.piece.ho c.piece.base c.piece.hb
      c.piece.unitVector c.piece.hd c.piece.hL c.piece.unitDet c.piece.unitNormal)
    rfl rfl

end GaugeCollar

end Wormholes.PinPlus
