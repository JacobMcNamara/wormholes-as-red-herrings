module

public import Wormholes.GermGaugeIsomorphism
public import Wormholes.PinPlusGaugeCollar
public import Wormholes.PinPlusProductNaturality

/-!
# Naturality with an independent covering on the spacetime collar

The auxiliary map may be an arbitrary germ over the given spacetime
map. Its compatibility with reflection follows already from naturality
at the level of the frames with their orientation and normal.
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

local notation "gaugeGermMap" => gaugeGerm c.cover

theorem frameProj_open : IsOpenMap c.label.frameProj.proj :=
  IsOpenMap.id.prodMap
    (c.piece.atlas.frameCore c.piece.ho c.piece.base c.piece.hb).isOpenMap_proj

theorem frameProj_surj : ∀ x ∈ c.label.space.slice,
    ∃ y ∈ c.label.frame.cover.base.slice, c.label.frameProj.proj y = x := by
  rintro ⟨s, x⟩ hx
  let y : (c.piece.atlas.frameCore c.piece.ho c.piece.base c.piece.hb).TotalSpace :=
    ⟨x, (1 : V ≃ₗᵢ[ℝ] V)⟩
  exact ⟨(s, y), hx, rfl⟩

theorem eq_ident_iff (u : c.label ⟶ c.label) :
    u = 𝟙 c.label ↔ u.frame = 𝟙 c.label.frame ∧ u.gauge.FixesSlice :=
  FrameAndGaugeCovers.eq_ident_iff_frame_onSlice c.frameProj_open c.frameProj_surj
    c.cover.isLocalHomeomorph.isLocallyInjective u

variable (d : GaugeCollar V) (f : c.label ⟶ d.label)

theorem natural_iff_frame :
    c.rho ≫ (FrameAndGaugeCovers.reverseArrowOfTime V).map ((FrameAndGaugeCovers.bar V).map f) = f ≫ d.rho ↔
    c.piece.rhoOnCover ≫ (OrientedCoverWithNormal.reverseArrowOfTime V).map ((OrientedCoverWithNormal.bar
      V).map f.frame) =
      f.frame ≫ d.piece.rhoOnCover := by
  refine (FrameAndGaugeCovers.eq_iff_frame_onSlice c.frameProj_open c.frameProj_surj
    d.cover.isLocalHomeomorph.isLocallyInjective).trans ?_
  refine and_iff_left ?_
  change ((gaugeGermMap).trans f.gauge).onSlice = (f.gauge.trans (gaugeGerm d.cover)).onSlice
  have hc : (gaugeGermMap).onSlice = Homeomorph.refl _ := gaugeGerm_fixed c.cover
  have hd : (gaugeGerm d.cover).onSlice = Homeomorph.refl _ := gaugeGerm_fixed d.cover
  erw [Arrow.onSlice_trans, Arrow.onSlice_trans, hc, hd]
  exact Homeomorph.ext (fun _ => rfl)

local notation "pinCore" => c.piece.atlas.pinCore c.piece.ho c.piece.base c.piece.hb
local notation "Q" => d.piece.atlas.pinCore d.piece.ho d.piece.base d.piece.hb
local notation "D" => c.piece.atlas.lifts.act c.piece.ho c.piece.base c.piece.hb c.piece.atlas.continuous
local notation "D'" => d.piece.atlas.lifts.act d.piece.ho d.piece.base d.piece.hb d.piece.atlas.continuous

theorem natural_product (e : (pinCore).TotalSpace ≃ₜ (Q).TotalSpace)
    (htop : f.frame.germ.top = vertical e)
    (he : ∀ p g, e (D p g) = D' (e p) g) :
    c.rho ≫ (FrameAndGaugeCovers.reverseArrowOfTime V).map ((FrameAndGaugeCovers.bar V).map f) = f ≫ d.rho := by
  apply (c.natural_iff_frame d f).mpr
  exact c.piece.atlas.typed_product_natural c.piece.ho c.piece.base c.piece.hb
    c.piece.unitVector c.piece.hd c.piece.hL c.piece.unitDet c.piece.unitNormal
    d.piece.atlas d.piece.ho d.piece.base d.piece.hb
    d.piece.unitVector d.piece.hd d.piece.hL d.piece.unitDet d.piece.unitNormal f.frame e htop he

end Wormholes.PinPlus.GaugeCollar
