module

public import Wormholes.PinPlusGermUnique

/-!
# Normal coordinates under changes of frame and the lift of ρ

The central deck transformation fixes both the normal coordinates
and the orientation class. The lift of ρ reverses the coordinates of
the given geometric normal on either orientation reduction.
-/

public section

namespace Wormholes.PinPlus.PinAtlas

open Submodule

variable {VectorSpace ModelSpace M : Type*} [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  [TopologicalSpace M] [ChartedSpace ModelSpace M]
  {V DetLine : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup DetLine] [InnerProductSpace ℝ DetLine]
  {ChartIndex : Type*} {cover : ChartIndex → Set M} {cocycle : Cocycle cover (V ≃ₗᵢ[ℝ] V)}
  (pinAtlas : PinAtlas smoothModel cocycle) (ho : ∀ i, IsOpen (cover i)) (base : M → ChartIndex) (hb : ∀ x,
    x ∈ cover (base x))
  (unitVector : DetLine) (hd : ‖unitVector‖ = 1) (hL : Module.finrank ℝ DetLine = 1)
  (unitDet : UnitDetSection smoothModel cocycle DetLine) (unitNormal : UnitNormal smoothModel cocycle)

local notation "pinCore" => pinAtlas.pinCore ho base hb
local notation "atlasAction" => pinAtlas.lifts.act ho base hb pinAtlas.continuous
local notation "orientedFrame" => pinAtlas.oriented ho base hb unitVector
local notation "frameNormal" => pinAtlas.frameNormal ho base hb unitNormal
local notation "R" => pinAtlas.normalMap ho base hb unitNormal
local notation "π₊" => pinProjection V

theorem frameNormal_opposite (p : (pinCore).TotalSpace) :
    pinAtlas.frameNormal ho base hb unitNormal.opposite p = -(frameNormal p) :=
  map_neg (π₊ (show pinPlus V from p.snd)).symm (unitNormal.coord (base p.proj) p.proj)

theorem frameNormal_act (p : (pinCore).TotalSpace) (k : pinPlus V) :
    frameNormal (atlasAction p k) = (π₊ k).symm (frameNormal p) := by
  change (π₊ ((show pinPlus V from p.snd) * k)).symm (unitNormal.coord (base p.proj) p.proj) = _
  rw [map_mul]
  rfl

theorem frameNormal_normalMap (p : (pinCore).TotalSpace) : frameNormal (R p) = -(frameNormal p) := by
  rw [normalMap, frameNormal_act, pinProjection_reflection, reflection_symm,
    reflection_orthogonalComplement_singleton_eq_neg]

theorem frameNormal_deck [Nontrivial V] (p : (pinCore).TotalSpace) :
    frameNormal (atlasAction p (pinDeck V)) = frameNormal p := by
  rw [frameNormal_act, pinProjection_deck]
  rfl

theorem deck_oriented_iff [Nontrivial V] (p : (pinCore).TotalSpace) :
    atlasAction p (pinDeck V) ∈ orientedFrame unitDet ↔ p ∈ orientedFrame unitDet := by
  let i := base p.proj
  rw [mem_oriented_iff pinAtlas ho base hb unitVector unitDet i (atlasAction p (pinDeck V)) (hb p.proj),
    mem_oriented_iff pinAtlas ho base hb unitVector unitDet i p (hb _), localDet_act, pinProjection_deck]
  change LinearMap.det (LinearMap.id : V →ₗ[ℝ] V) • pinAtlas.localDet ho base hb unitVector i p =
      unitDet.coord i p.proj ↔ _
  rw [LinearMap.det_id, one_smul]

theorem frameNormal_extendRho [FiniteDimensional ℝ DetLine] (p : (pinCore).TotalSpace) :
    frameNormal (pinAtlas.extendRho ho base hb unitVector hd hL unitDet unitNormal p) = -(frameNormal p) := by
  rcases pinAtlas.oriented_cases ho base hb unitVector unitDet hd hL p with h|h
  · rw [pinAtlas.extendRho_on ho base hb unitVector hd hL unitDet unitNormal p h, frameNormal_normalMap]
  · have hr := pinAtlas.frameNormal_normalMap ho base hb unitNormal.opposite p
    rw [frameNormal_opposite, frameNormal_opposite, neg_inj] at hr
    rw [pinAtlas.extendRho_on_opposite ho base hb unitVector hd hL unitDet unitNormal p h, hr]

end Wormholes.PinPlus.PinAtlas
