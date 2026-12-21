module

public import Wormholes.PinCGerm
public import Wormholes.PinCProjectedRho
public import Wormholes.GermLiftComposite
public import Wormholes.GermCoverReversal

/-!
# The Hermitian map of the coupled frame and line cover

The same underlying double cover supports both changes of labels. The
ambient map reverses cylinder time and the squared phase is preserved.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC

open scoped Manifold ContDiff

variable {VectorSpace ModelSpace M : Type*} [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  [TopologicalSpace M] [ChartedSpace ModelSpace M] {s : Set M}

open CliffordAlgebra

variable {V DetLine : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup DetLine] [InnerProductSpace ℝ DetLine]

local notation "C[" X "]" => CliffordAlgebra (form X)

variable [FiniteDimensional ℝ V]
  {ChartIndex : Type*} {chartCover : ChartIndex → Set M} {cocycle₁ : Cocycle chartCover (V ≃ₗᵢ[ℝ] V)}

local notation "π₊" => pinProjection V


variable [Nontrivial V] (cocycle₂ : Cocycle chartCover (pinC V))
variable (ho : ∀ i, IsOpen (chartCover i)) (base : M → ChartIndex) (hb : ∀ x, x ∈ chartCover (base x))
  (hc : ∀ i j, ContinuousOn (cocycle₂.transition i j) (chartCover i ∩ chartCover j))

variable (unitVector : DetLine) (hd : ‖unitVector‖ = 1) (hL : Module.finrank ℝ DetLine = 1)
  (unitDet : UnitDetSection smoothModel (cocycle₂.map (frame V)) DetLine) (unitNormal : UnitNormal smoothModel
    (cocycle₂.map (frame V)))

local notation "bundleCore" => cocycle₂.core ho base hb hc
local notation "projectedCore" => projectCore cocycle₂ ho base hb hc

local notation "bundleReflection" => bundleRho cocycle₂ ho base hb hc unitVector hd hL unitDet unitNormal

local notation "Y" => oriented cocycle₂ ho base hb hc unitVector
local notation "normalSection" => frameNormal cocycle₂ ho base hb hc unitNormal

open Wormholes.Spatial.Germ
open Wormholes.Spatial.Germ.Cylinder

local notation "frameProjection" => frameProjection cocycle₂ ho base hb hc
local notation "B" => baseProjection cocycle₂ ho base hb hc
local notation "δ" => deckGerm cocycle₂ ho base hb hc

local notation "rhoGerm" => rhoGerm cocycle₂ ho base hb hc unitVector hd hL unitDet unitNormal

open CategoryTheory
local notation "frameReflection" => frameReflection cocycle₂ ho base hb hc unitNormal

def frameGerm : Arrow (zero (projectedCore).TotalSpace) (zero (projectedCore).TotalSpace) := reflected (frameReflection)

local notation "frameGermMap" => frameGerm cocycle₂ ho base hb hc unitNormal

theorem frameGerm_lifts : (frameGermMap).Lifts (B) (B) (Arrow.mk (reflection M)) := by
  rw [← reflected_refl]
  exact reflected_lifts _ _ _ _ _ _ (frameReflection_proj cocycle₂ ho base hb hc unitNormal)

theorem rhoGerm_lifts : (rhoGerm).Lifts (frameProjection) (frameProjection) (frameGermMap) :=
  reflected_lifts _ _ _ _ _ _ (bundleRho_projects cocycle₂ ho base hb hc unitVector hd hL unitDet unitNormal)

theorem rhoGerm_ambient : (rhoGerm).Lifts ((frameProjection).comp (B)) ((frameProjection).comp (B)) (Arrow.mk (reflection M)) :=
  (rhoGerm_lifts cocycle₂ ho base hb hc unitVector hd hL unitDet unitNormal).compose_projection
    (frameGerm_lifts cocycle₂ ho base hb hc unitNormal)

theorem rhoGerm_unique {f : Arrow (zero (bundleCore).TotalSpace) (zero (bundleCore).TotalSpace)}
    (hf : f.Lifts (frameProjection) (frameProjection) (frameGermMap))
    (hw : ∀ p, f.onSlice (zeroHomeomorph _ p) = zeroHomeomorph _ (bundleReflection p)) : f = rhoGerm := by
  apply (hf.eq_iff_onSlice (rhoGerm_lifts cocycle₂ ho base hb hc unitVector hd hL unitDet unitNormal)
    (frameProjection_local cocycle₂ ho base hb hc)).mpr
  apply Homeomorph.ext
  intro x
  obtain ⟨p, rfl⟩ := (zeroHomeomorph _).surjective x
  exact (hw p).trans (rhoGerm_onSlice cocycle₂ ho base hb hc unitVector hd hL unitDet unitNormal p).symm

local notation "Γ" => collarCover cocycle₂ ho base hb hc

def orientedCover : OrientedCoverWithNormal V where
  cover := Γ
  oriented := {x : zero (bundleCore).TotalSpace | x.val.2 ∈ Y unitDet}
  normal x := normalSection x.val.2
  deck_orientation := by
    intro x
    change (((δ).onSlice x).val.2 ∈ Y unitDet) ↔ x.val.2 ∈ Y unitDet
    obtain ⟨p, rfl⟩ := (zeroHomeomorph _).surjective x
    rw [deckGerm_onSlice]
    exact deck_oriented_iff cocycle₂ ho base hb hc unitVector unitDet p
  deck_normal := by
    intro x
    change normalSection ((δ).onSlice x).val.2 = normalSection x.val.2
    obtain ⟨p, rfl⟩ := (zeroHomeomorph _).surjective x
    rw [deckGerm_onSlice]
    exact frameNormal_deck cocycle₂ ho base hb hc unitNormal p

local notation "L₀" => orientedCover cocycle₂ ho base hb hc unitVector unitDet unitNormal

include hd hL in
theorem orientedCover_bar :
    (L₀).conjugate = orientedCover cocycle₂ ho base hb hc unitVector unitDet.opposite unitNormal := by
  unfold OrientedCoverWithNormal.conjugate orientedCover
  congr 1
  ext x
  change x.val.2 ∈ (Y unitDet)ᶜ ↔ x.val.2 ∈ Y unitDet.opposite
  rw [oriented_compl cocycle₂ ho base hb hc unitVector hd hL unitDet]

theorem orientedCover_reverseArrowOfTime :
    (L₀).reversed = orientedCover cocycle₂ ho base hb hc unitVector unitDet unitNormal.opposite := by
  unfold OrientedCoverWithNormal.reversed orientedCover
  congr 1
  funext x
  exact (frameNormal_opposite cocycle₂ ho base hb hc unitNormal x.val.2).symm

include hd hL in
theorem orientedCover_both :
    (L₀).conjugate.reversed = orientedCover cocycle₂ ho base hb hc unitVector unitDet.opposite
      unitNormal.opposite := by
  rw [orientedCover_bar cocycle₂ ho base hb hc unitVector hd hL unitDet unitNormal, orientedCover_reverseArrowOfTime]


def liftedChange : DoubleCover.Change (Γ) (Γ) :=
  ⟨rhoGerm, frameGermMap, rhoGerm_lifts cocycle₂ ho base hb hc unitVector hd hL unitDet unitNormal⟩

theorem lifted_orientation (x : zero (bundleCore).TotalSpace) :
    (rhoGerm).onSlice x ∈ (L₀).orientedᶜ ↔ x ∈ (L₀).oriented := by
  obtain ⟨p, rfl⟩ := (zeroHomeomorph _).surjective x
  rw [rhoGerm_onSlice]
  change bundleReflection p ∈ (Y unitDet)ᶜ ↔ p ∈ Y unitDet
  rw [oriented_compl cocycle₂ ho base hb hc unitVector hd hL unitDet]
  exact bundleRho_exchange cocycle₂ ho base hb hc unitVector hd hL unitDet unitNormal p

theorem lifted_normal (x : zero (bundleCore).TotalSpace) :
    (L₀).normal ((rhoGerm).onSlice x) = -(L₀).normal x := by
  obtain ⟨p, rfl⟩ := (zeroHomeomorph _).surjective x
  rw [rhoGerm_onSlice]
  exact bundleRho_normal cocycle₂ ho base hb hc unitVector hd hL unitDet unitNormal p

def rhoOnCover : (L₀) ⟶ (L₀).conjugate.reversed where
  germ := liftedChange cocycle₂ ho base hb hc unitVector hd hL unitDet unitNormal
  orientation := lifted_orientation cocycle₂ ho base hb hc unitVector hd hL unitDet unitNormal
  normal x := (congrArg Neg.neg (lifted_normal cocycle₂ ho base hb hc unitVector hd hL unitDet unitNormal
    x)).trans (neg_neg _)

end Wormholes.PinPlus.PinC
