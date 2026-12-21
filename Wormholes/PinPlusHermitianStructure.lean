module

public import Wormholes.PinPlusCoverOnSlice
public import Wormholes.PinPlusNormalAction
public import Wormholes.GermCoverReversal

/-!
# The double cover of the frame bundle over a product neighborhood

The orientation reduction and the normal in each frame give the
data of `OrientedCoverWithNormal`. Changing either leaves the double
cover fixed. The lifted reflection gives ρ_B : B ⟶ B̄^∨.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus

open scoped Manifold ContDiff

variable {VectorSpace ModelSpace M : Type*} [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  [TopologicalSpace M] [ChartedSpace ModelSpace M] {s : Set M}

open CliffordAlgebra

variable {V DetLine : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup DetLine] [InnerProductSpace ℝ DetLine]

local notation "C[" X "]" => CliffordAlgebra (form X)

variable [FiniteDimensional ℝ V]
  {ChartIndex : Type*} {chartCover : ChartIndex → Set M} {cocycle : Cocycle chartCover (V ≃ₗᵢ[ℝ] V)}

local notation "π₊" => pinProjection V


namespace PinAtlas

variable (pinAtlas : PinAtlas smoothModel cocycle) (ho : ∀ i, IsOpen (chartCover i)) (base : M → ChartIndex)
  (hb : ∀ x, x ∈ chartCover (base x))

local notation "pinCore" => pinAtlas.pinCore ho base hb
local notation "frameCore" => pinAtlas.frameCore ho base hb

variable (unitVector : DetLine) (hd : ‖unitVector‖ = 1) (hL : Module.finrank ℝ DetLine = 1)
  (unitDet : UnitDetSection smoothModel cocycle DetLine) (unitNormal : UnitNormal smoothModel cocycle)

local notation "orientedFrame" => pinAtlas.oriented ho base hb unitVector

variable [Nontrivial V]

local notation "rhoExtension" => pinAtlas.extendRho ho base hb unitVector hd hL unitDet unitNormal

open Wormholes.Spatial.Germ
open Wormholes.Spatial.Germ.Cylinder


local notation "frameProjection" => pinAtlas.frameProjection ho base hb
local notation "frameGerm" => pinAtlas.frameGerm ho base hb unitNormal
local notation "rhoGerm" => pinAtlas.rhoGerm ho base hb unitVector hd hL unitDet unitNormal
local notation "δ" => pinAtlas.deckGerm ho base hb

open CategoryTheory

local notation "frameNormal" => pinAtlas.frameNormal ho base hb unitNormal

def collarCover : DoubleCover where
  total := { space := ℝ × (pinCore).TotalSpace, slice := zero (pinCore).TotalSpace }
  base := { space := ℝ × (frameCore).TotalSpace, slice := zero (frameCore).TotalSpace }
  proj := frameProjection
  openMap := pinAtlas.frameProjection_open ho base hb
  surj := pinAtlas.frameProjection_onSlice_surj ho base hb
  loc := pinAtlas.frameProjection_local ho base hb
  deck := δ
  overId := pinAtlas.deckGerm_lifts ho base hb
  free := pinAtlas.deckGerm_onSlice_ne ho base hb
  two := pinAtlas.frameProjection_onSlice_two ho base hb

local notation "Γ" => pinAtlas.collarCover ho base hb

def orientedCover : OrientedCoverWithNormal V where
  cover := Γ
  oriented := {x : zero (pinCore).TotalSpace | x.val.2 ∈ orientedFrame unitDet}
  normal x := frameNormal x.val.2
  deck_orientation := by
    intro x
    change (((δ).onSlice x).val.2 ∈ orientedFrame unitDet) ↔ x.val.2 ∈ orientedFrame unitDet
    obtain ⟨p, rfl⟩ := (zeroHomeomorph _).surjective x
    rw [deckGerm_onSlice]
    exact pinAtlas.deck_oriented_iff ho base hb unitVector unitDet p
  deck_normal := by
    intro x
    change frameNormal ((δ).onSlice x).val.2 = frameNormal x.val.2
    obtain ⟨p, rfl⟩ := (zeroHomeomorph _).surjective x
    rw [deckGerm_onSlice]
    exact pinAtlas.frameNormal_deck ho base hb unitNormal p

local notation "L₀" => pinAtlas.orientedCover ho base hb unitVector unitDet unitNormal

include hd hL in
theorem orientedCover_bar :
    (L₀).conjugate = pinAtlas.orientedCover ho base hb unitVector unitDet.opposite unitNormal := by
  unfold OrientedCoverWithNormal.conjugate orientedCover
  congr 1
  ext x
  change x.val.2 ∈ (orientedFrame unitDet)ᶜ ↔ x.val.2 ∈ orientedFrame unitDet.opposite
  rw [pinAtlas.oriented_compl ho base hb unitVector unitDet hd hL]

theorem orientedCover_reverseArrowOfTime :
    (L₀).reversed = pinAtlas.orientedCover ho base hb unitVector unitDet unitNormal.opposite := by
  unfold OrientedCoverWithNormal.reversed orientedCover
  congr 1
  funext x
  exact (pinAtlas.frameNormal_opposite ho base hb unitNormal x.val.2).symm

include hd hL in
theorem orientedCover_both :
    (L₀).conjugate.reversed = pinAtlas.orientedCover ho base hb unitVector unitDet.opposite
      unitNormal.opposite := by
  rw [pinAtlas.orientedCover_bar ho base hb unitVector hd hL unitDet unitNormal, orientedCover_reverseArrowOfTime]

variable [FiniteDimensional ℝ DetLine]

def liftedChange : DoubleCover.Change (Γ) (Γ) :=
  ⟨rhoGerm, frameGerm, pinAtlas.rhoGerm_lifts ho base hb unitVector hd hL unitDet unitNormal⟩

theorem lifted_orientation (x : zero (pinCore).TotalSpace) :
    (rhoGerm).onSlice x ∈ (L₀).orientedᶜ ↔ x ∈ (L₀).oriented := by
  obtain ⟨p, rfl⟩ := (zeroHomeomorph _).surjective x
  rw [rhoGerm_onSlice]
  change rhoExtension p ∈ (orientedFrame unitDet)ᶜ ↔ p ∈ orientedFrame unitDet
  rw [pinAtlas.oriented_compl ho base hb unitVector unitDet hd hL]
  exact pinAtlas.rhoEquiv_exchange ho base hb unitVector hd hL unitDet unitNormal p

theorem lifted_normal (x : zero (pinCore).TotalSpace) :
    (L₀).normal ((rhoGerm).onSlice x) = -(L₀).normal x := by
  obtain ⟨p, rfl⟩ := (zeroHomeomorph _).surjective x
  rw [rhoGerm_onSlice]
  exact pinAtlas.frameNormal_extendRho ho base hb unitVector hd hL unitDet unitNormal p

def rhoOnCover : (L₀) ⟶ (L₀).conjugate.reversed where
  germ := pinAtlas.liftedChange ho base hb unitVector hd hL unitDet unitNormal
  orientation := pinAtlas.lifted_orientation ho base hb unitVector hd hL unitDet unitNormal
  normal x := (congrArg Neg.neg (pinAtlas.lifted_normal ho base hb unitVector hd hL unitDet unitNormal
    x)).trans (neg_neg _)

end PinAtlas

end Wormholes.PinPlus
