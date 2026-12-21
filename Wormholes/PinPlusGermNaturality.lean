module

public import Wormholes.PinPlusRhoNaturality
public import Wormholes.PinPlusGermUnique
public import Wormholes.PinPlusCoverOnSlice
public import Wormholes.GermLiftDescent

/-!
# Naturality of the lifted normal reflection as a germ

The Pin germ intertwines the lifts of ρ exactly when the projected germ
intertwines the frame reflections. For the lifting direction, preservation
of the right action, orientation and normal is needed only on the slice.
-/

public section

namespace Wormholes.PinPlus.PinAtlas

open Wormholes.Spatial.Germ
open Wormholes.Spatial.Germ.Cylinder

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable {VectorSpace ModelSpace M : Type*} [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  [TopologicalSpace M] [ChartedSpace ModelSpace M]
  {DetLine : Type*} [NormedAddCommGroup DetLine] [InnerProductSpace ℝ DetLine] [FiniteDimensional ℝ DetLine]
  {ChartIndex : Type*} {cover : ChartIndex → Set M} {cocycle : Cocycle cover (V ≃ₗᵢ[ℝ] V)}
  (pinAtlas : PinAtlas smoothModel cocycle) (ho : ∀ i, IsOpen (cover i)) (base : M → ChartIndex) (hb : ∀ x,
    x ∈ cover (base x))
  (unitVector : DetLine) (hd : ‖unitVector‖ = 1) (hL : Module.finrank ℝ DetLine = 1)
  (unitDet : UnitDetSection smoothModel cocycle DetLine) (unitNormal : UnitNormal smoothModel cocycle)

variable {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {smoothModel' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M'] [ChartedSpace H' M']
  {L' : Type*} [NormedAddCommGroup L'] [InnerProductSpace ℝ L'] [FiniteDimensional ℝ L']
  {J' : Type*} {U' : J' → Set M'} {cocycle' : Cocycle U' (V ≃ₗᵢ[ℝ] V)}
  (pinAtlas' : PinAtlas smoothModel' cocycle') (ho' : ∀ i, IsOpen (U' i)) (base' : M' → J')
  (hb' : ∀ x, x ∈ U' (base' x))
  (d' : L') (hd' : ‖d'‖ = 1) (hL' : Module.finrank ℝ L' = 1)
  (unitDet' : UnitDetSection smoothModel' cocycle' L') (unitNormal' : UnitNormal smoothModel' cocycle')

local notation "pinCore" => pinAtlas.pinCore ho base hb
local notation "atlasAction" => pinAtlas.lifts.act ho base hb pinAtlas.continuous
local notation "orientedFrame" => pinAtlas.oriented ho base hb unitVector
local notation "frameNormal" => pinAtlas.frameNormal ho base hb unitNormal
local notation "rhoExtension" => pinAtlas.extendRho ho base hb unitVector hd hL unitDet unitNormal

local notation "P'" => pinAtlas'.pinCore ho' base' hb'
local notation "D'" => pinAtlas'.lifts.act ho' base' hb' pinAtlas'.continuous
local notation "Y'" => pinAtlas'.oriented ho' base' hb' d'
local notation "N'" => pinAtlas'.frameNormal ho' base' hb' unitNormal'

variable [Nontrivial V]

local notation "frameCore" => pinAtlas.frameCore ho base hb
local notation "frameProjection" => pinAtlas.frameProjection ho base hb
local notation "rhoGerm" => pinAtlas.rhoGerm ho base hb unitVector hd hL unitDet unitNormal
local notation "frameGerm" => pinAtlas.frameGerm ho base hb unitNormal
local notation "O'" => pinAtlas'.frameCore ho' base' hb'
local notation "Q'" => pinAtlas'.frameProjection ho' base' hb'
local notation "A'" => pinAtlas'.rhoGerm ho' base' hb' d' hd' hL' unitDet' unitNormal'
local notation "G'" => pinAtlas'.frameGerm ho' base' hb' unitNormal'

local notation "w[" f "," p "]" => Prod.snd (Subtype.val ((Arrow.onSlice f) (zeroHomeomorph _ p)))

theorem rhoGerm_natural_descend
    (f : Arrow (zero (pinCore).TotalSpace) (zero (P').TotalSpace))
    (k : Arrow (zero (frameCore).TotalSpace) (zero (O').TotalSpace)) (hf : f.Lifts (frameProjection) (Q') k)
    (h : (rhoGerm).trans f = f.trans (A')) : (frameGerm).trans k = k.trans (G') := by
  have hl := (pinAtlas.rhoGerm_lifts ho base hb unitVector hd hL unitDet unitNormal).trans hf
  rw [h] at hl
  exact hl.base_unique (hf.trans (pinAtlas'.rhoGerm_lifts ho' base' hb' d' hd' hL' unitDet' unitNormal'))
    (pinAtlas.frameProjection_open ho base hb) (pinAtlas.frameProjection_onSlice_surj ho base hb)

theorem rhoGerm_natural_iff
    (f : Arrow (zero (pinCore).TotalSpace) (zero (P').TotalSpace))
    (k : Arrow (zero (frameCore).TotalSpace) (zero (O').TotalSpace)) (hf : f.Lifts (frameProjection) (Q') k)
    (he : ∀ p g, w[f,atlasAction p g] = D' w[f,p] g)
    (ho₂ : ∀ p ∈ orientedFrame unitDet, w[f,p] ∈ Y' unitDet') (hn : ∀ p ∈ orientedFrame unitDet, N' w[f,p] =
      frameNormal p) :
    (rhoGerm).trans f = f.trans (A') ↔ (frameGerm).trans k = k.trans (G') := by
  refine ⟨pinAtlas.rhoGerm_natural_descend ho base hb unitVector hd hL unitDet unitNormal
    pinAtlas' ho' base' hb' d' hd' hL' unitDet' unitNormal' f k hf, fun h => ?_⟩
  have hl := (pinAtlas.rhoGerm_lifts ho base hb unitVector hd hL unitDet unitNormal).trans hf
  rw [h] at hl
  apply (hl.eq_iff_onSlice (hf.trans (pinAtlas'.rhoGerm_lifts ho' base' hb' d' hd' hL' unitDet' unitNormal'))
    (pinAtlas'.frameProjection_local ho' base' hb')).mpr
  rw [Arrow.onSlice_trans, Arrow.onSlice_trans]
  apply Homeomorph.ext
  intro x
  obtain ⟨p, rfl⟩ := (zeroHomeomorph _).surjective x
  have hw (q : (pinCore).TotalSpace) : f.onSlice (zeroHomeomorph _ q) = zeroHomeomorph _ w[f,q] :=
    ((zeroHomeomorph _).apply_symm_apply (f.onSlice (zeroHomeomorph _ q))).symm
  change f.onSlice ((rhoGerm).onSlice (zeroHomeomorph _ p)) = (A').onSlice (f.onSlice (zeroHomeomorph _ p))
  rw [rhoGerm_onSlice, hw (rhoExtension p), hw p, rhoGerm_onSlice]
  exact congrArg (zeroHomeomorph _) (pinAtlas.extendRho_natural ho base hb unitVector hd hL unitDet unitNormal
    pinAtlas' ho' base' hb' d' hd' hL' unitDet' unitNormal' (fun q => w[f,q]) he ho₂ hn p)

end Wormholes.PinPlus.PinAtlas
