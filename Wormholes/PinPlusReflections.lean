module

public import Wormholes.PinPlusNormal
public import Wormholes.PinPlusNormalInFrame

/-!
# Compositions of a lifted reflection on a cooriented slice

The inverse homeomorphism uses the opposite coorientation. Iterating
the same lift acts by the deck element over the original frame.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus

open scoped Manifold ContDiff

variable {VectorSpace ModelSpace M : Type*} [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  [TopologicalSpace M] [ChartedSpace ModelSpace M] {s : Set M}

open CliffordAlgebra

variable {V L : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]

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

open Submodule

variable (unitNormal : UnitNormal smoothModel cocycle)

local notation "frameNormal" => pinAtlas.frameNormal ho base hb unitNormal

def normalMap (p : (pinCore).TotalSpace) : (pinCore).TotalSpace :=
  atlasAction p (reflectionLift (frameNormal p) (pinAtlas.frameNormal_unit ho base hb unitNormal p))

local notation "R" => pinAtlas.normalMap ho base hb unitNormal

theorem normalMap_proj (p : (pinCore).TotalSpace) : (pinCore).proj (R p) = (pinCore).proj p := rfl

theorem continuous_normalMap : Continuous (R) := by
  have hu : Continuous (fun p : (pinCore).TotalSpace =>
      (⟨frameNormal p, pinAtlas.frameNormal_unit ho base hb unitNormal p⟩ : {v : V // ‖v‖ = 1})) :=
    (pinAtlas.continuous_frameNormal ho base hb unitNormal).subtype_mk _
  exact (pinAtlas.lifts.continuous_act ho base hb pinAtlas.continuous).comp
    (continuous_id.prodMk ((continuous_reflectionLift V).comp hu))

theorem normalMap_local (i : ChartIndex) (p : (pinCore).TotalSpace) (hi : p.proj ∈ cover i) :
    ((pinCore).localTriv i (R p)).2 = ((pinCore).localTriv i p).2 *
      normalLiftInFrame ((pinCore).localTriv i p).2 (unitNormal.coord i p.proj) (unitNormal.unit i _ hi) := by
  rw [normalMap, Cocycle.localTriv_act]
  exact congrArg (fun g => ((pinCore).localTriv i p).2 * g)
    (Subtype.ext (congrArg (ι (form V)) (pinAtlas.frameNormal_local ho base hb unitNormal i p hi)))

theorem normalMap_projection (i : ChartIndex) (p : (pinCore).TotalSpace) (hi : p.proj ∈ cover i) :
    ((frameCore).localTriv i (pinAtlas.project ho base hb (R p))).2 =
      (ℝ ∙ unitNormal.coord i p.proj)ᗮ.reflection * ((frameCore).localTriv i (pinAtlas.project ho base hb
        p)).2 := by
  rw [project_local, project_local]
  simp only [Prod.map_snd, normalMap_local pinAtlas ho base hb unitNormal i p hi, normalLiftInFrame_projection]

theorem normalMap_reverse (p : (pinCore).TotalSpace) :
    pinAtlas.normalMap ho base hb unitNormal.opposite (R p) = p := by
  obtain ⟨x, g⟩ := p
  change pinPlus V at g
  exact congrArg (fun w : pinPlus V => (⟨x, w⟩ : (pinCore).TotalSpace))
    (normalLiftInFrame_reverse g (unitNormal.coord (base x) x) (unitNormal.unit _ _ (hb x)))

def normalEquiv : (pinCore).TotalSpace ≃ₜ (pinCore).TotalSpace where
  toFun := R
  invFun := pinAtlas.normalMap ho base hb unitNormal.opposite
  left_inv := pinAtlas.normalMap_reverse ho base hb unitNormal
  right_inv := by
    intro p
    simpa only [UnitNormal.opposite_twice] using pinAtlas.normalMap_reverse ho base hb unitNormal.opposite p
  continuous_toFun := pinAtlas.continuous_normalMap ho base hb unitNormal
  continuous_invFun := pinAtlas.continuous_normalMap ho base hb unitNormal.opposite

variable [Nontrivial V]

theorem normalMap_repeat (p : (pinCore).TotalSpace) : R (R p) = atlasAction p (pinDeck V) := by
  obtain ⟨x, g⟩ := p
  change pinPlus V at g
  exact congrArg (fun w : pinPlus V => (⟨x, w⟩ : (pinCore).TotalSpace))
    (normalLiftInFrame_repeat g (unitNormal.coord (base x) x) (unitNormal.unit _ _ (hb x)))

theorem normalMap_repeat_ne (p : (pinCore).TotalSpace) : R (R p) ≠ p := by
  rw [normalMap_repeat]
  exact fun he => pinDeck_ne_one
    ((pinAtlas.lifts.existsUnique_act ho base hb pinAtlas.continuous p p rfl).unique he
      (pinAtlas.lifts.act_one ho base hb pinAtlas.continuous p))

theorem normalMap_repeat_project (p : (pinCore).TotalSpace) :
    pinAtlas.project ho base hb (R (R p)) = pinAtlas.project ho base hb p := by
  rw [normalMap_repeat, project_deck]

end PinAtlas

end Wormholes.PinPlus
