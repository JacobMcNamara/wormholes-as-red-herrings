module

public import Wormholes.PinPlusRhoOnConjugate
public import Wormholes.PinPlusFrameReflection
public import Wormholes.GermCylinderLift
public import Wormholes.GermLiftComposite

/-!
# The Pin lift of time reflection in the product neighborhood

The lift first covers reflection on the orthogonal frame bundle. This
covers reflection in the time coordinate on the ambient product. Equality of
lifts above that frame germ can be tested entirely at time zero.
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
  {ChartIndex : Type*} {cover : ChartIndex → Set M} {cocycle : Cocycle cover (V ≃ₗᵢ[ℝ] V)}

local notation "π₊" => pinProjection V


namespace PinAtlas

variable (pinAtlas : PinAtlas smoothModel cocycle) (ho : ∀ i, IsOpen (cover i)) (base : M → ChartIndex)
  (hb : ∀ x, x ∈ cover (base x))

local notation "pinCore" => pinAtlas.pinCore ho base hb
local notation "frameCore" => pinAtlas.frameCore ho base hb
local notation "atlasAction" => pinAtlas.lifts.act ho base hb pinAtlas.continuous

variable [FiniteDimensional ℝ DetLine] (unitVector : DetLine) (hd : ‖unitVector‖ = 1)
  (hL : Module.finrank ℝ DetLine = 1)
  (unitDet : UnitDetSection smoothModel cocycle DetLine) (unitNormal : UnitNormal smoothModel cocycle)


variable [Nontrivial V]

local notation "rhoExtension" => pinAtlas.extendRho ho base hb unitVector hd hL unitDet unitNormal
local notation "reflectionEquiv" => pinAtlas.rhoEquiv ho base hb unitVector hd hL unitDet unitNormal
local notation "deckTransformation" => pinDeck V

open Wormholes.Spatial.Germ
open Wormholes.Spatial.Germ.Cylinder

local notation "π" => pinAtlas.project ho base hb
local notation "frameReflection" => pinAtlas.frameReflection ho base hb unitNormal
local notation "Δ" => pinAtlas.deckEquiv ho base hb

theorem project_extendRho (p : (pinCore).TotalSpace) : π (rhoExtension p) = frameReflection (π p) := by
  rcases pinAtlas.oriented_cases ho base hb unitVector unitDet hd hL p with h|h
  · rw [pinAtlas.extendRho_on ho base hb unitVector hd hL unitDet unitNormal p h, project_normalMap]
  · rw [pinAtlas.extendRho_on_opposite ho base hb unitVector hd hL unitDet unitNormal p h,
      project_normalMap, frameReflection_opposite]

def frameProjection : Projection (zero (pinCore).TotalSpace) (zero (frameCore).TotalSpace) :=
  projection (π) (pinAtlas.project_covering ho base hb).continuous

def baseProjection : Projection (zero (frameCore).TotalSpace) (zero M) :=
  projection (frameCore).proj (frameCore).continuous_proj

local notation "frameProjection" => pinAtlas.frameProjection ho base hb
local notation "baseProjection" => pinAtlas.baseProjection ho base hb

theorem frameProjection_local : IsLocallyInjective (frameProjection).proj :=
  projection_locallyInjective (π) _ (pinAtlas.project_covering ho base hb).isLocalHomeomorph.isLocallyInjective

def frameGerm : Arrow (zero (frameCore).TotalSpace) (zero (frameCore).TotalSpace) := reflected (frameReflection)

def rhoGerm : Arrow (zero (pinCore).TotalSpace) (zero (pinCore).TotalSpace) := reflected (reflectionEquiv)

def deckGerm : Arrow (zero (pinCore).TotalSpace) (zero (pinCore).TotalSpace) := vertical (Δ)

local notation "frameGermMap" => pinAtlas.frameGerm ho base hb unitNormal
local notation "rhoGerm" => pinAtlas.rhoGerm ho base hb unitVector hd hL unitDet unitNormal
local notation "δ" => pinAtlas.deckGerm ho base hb

theorem frameGerm_opposite : pinAtlas.frameGerm ho base hb unitNormal.opposite = frameGermMap := by
  rw [frameGerm, frameGerm, frameReflection_opposite]

theorem frameGerm_square : (frameGermMap).trans (frameGermMap) = Arrow.refl _ := by
  have h : (frameReflection).trans (frameReflection) = Homeomorph.refl _ :=
    Homeomorph.ext fun x => pinAtlas.frameReflection_square ho base hb unitNormal x
  rw [frameGerm, reflected_trans_reflected, h, vertical_refl]

theorem frameGerm_lifts : (frameGermMap).Lifts (baseProjection) (baseProjection) (Arrow.mk (reflection M)) := by
  rw [← reflected_refl]
  exact reflected_lifts _ _ _ _ _ _ (pinAtlas.frameReflection_proj ho base hb unitNormal)

theorem rhoGerm_lifts : (rhoGerm).Lifts (frameProjection) (frameProjection) (frameGermMap) :=
  reflected_lifts _ _ _ _ _ _ (pinAtlas.project_extendRho ho base hb unitVector hd hL unitDet unitNormal)

theorem deckGerm_lifts : (δ).Lifts (frameProjection) (frameProjection) (Arrow.refl _) := by
  rw [← vertical_refl]
  exact vertical_lifts _ _ _ _ _ _ (pinAtlas.project_deck ho base hb)

theorem rhoGerm_ambient : (rhoGerm).Lifts ((frameProjection).comp (baseProjection)) ((frameProjection).comp (baseProjection)) (Arrow.mk (reflection M)) :=
  (pinAtlas.rhoGerm_lifts ho base hb unitVector hd hL unitDet unitNormal).compose_projection
    (pinAtlas.frameGerm_lifts ho base hb unitNormal)

theorem rhoGerm_timeReflection [IsManifold smoothModel ∞ M] [CompactSpace M] :
    (rhoGerm).Lifts ((frameProjection).comp (baseProjection)) ((frameProjection).comp (baseProjection)) (timeReflection smoothModel M).change.val :=
  pinAtlas.rhoGerm_ambient ho base hb unitVector hd hL unitDet unitNormal

theorem rhoGerm_onSlice (p : (pinCore).TotalSpace) :
    (rhoGerm).onSlice (zeroHomeomorph _ p) = zeroHomeomorph _ (rhoExtension p) := reflected_onSlice (reflectionEquiv) p

theorem deckGerm_onSlice (p : (pinCore).TotalSpace) :
    (δ).onSlice (zeroHomeomorph _ p) = zeroHomeomorph _ (atlasAction p (deckTransformation)) :=
      vertical_onSlice (Δ) p

theorem rhoGerm_unique {f : Arrow (zero (pinCore).TotalSpace) (zero (pinCore).TotalSpace)}
    (hf : f.Lifts (frameProjection) (frameProjection) (frameGermMap))
    (hw : ∀ p, f.onSlice (zeroHomeomorph _ p) = zeroHomeomorph _ (rhoExtension p)) : f = rhoGerm := by
  apply (hf.eq_iff_onSlice (pinAtlas.rhoGerm_lifts ho base hb unitVector hd hL unitDet unitNormal)
    (pinAtlas.frameProjection_local ho base hb)).mpr
  apply Homeomorph.ext
  intro x
  obtain ⟨p, rfl⟩ := (zeroHomeomorph _).surjective x
  exact (hw p).trans (pinAtlas.rhoGerm_onSlice ho base hb unitVector hd hL unitDet unitNormal p).symm

end PinAtlas

end Wormholes.PinPlus
