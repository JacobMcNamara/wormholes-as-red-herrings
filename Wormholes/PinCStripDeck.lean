module

public import Wormholes.PinCStripLabelLaws

/-!
# The deck transformation as a map of strips with time-dependent coframes

The central sign is invisible on both the orthogonal frames and the
determinant line. Its mixed transition functions therefore preserve the
tangent and connection laws, the orientation and the normal.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.TimeDependentCoframes.StripMap

variable {V M VectorSpace ChartIndex : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Nontrivial V] [FiniteDimensional ℝ V] [TopologicalSpace M]
  [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  {b : ℝ} {cover : ChartIndex → Set M} (coframes : TimeDependentCoframes V VectorSpace cover b)

def deckMap : StripMap coframes coframes le_rfl id where
  cont := continuous_id
  atlas := {
    change i j p := deck V * coframes.atlas.transition i j p
    compat i j k l p hi hj hk hl := by
      change coframes.atlas.transition k l p * (deck V * coframes.atlas.transition i k p) =
        deck V * coframes.atlas.transition j l p * coframes.atlas.transition i j p
      rw [← mul_assoc, ← deck_central, mul_assoc, mul_assoc (deck V) (coframes.atlas.transition j l p),
        coframes.atlas.transition_comp i k l p hi hk hl, coframes.atlas.transition_comp i j l p hi hj hl]
  }
  local_cont i j := continuousOn_const.mul (coframes.cont i j)
  spatial i j x hi hj := coframes.spatial_change i j x ⟨hi,hj⟩
  tangent i j p hi hj r v := by
    rw [map_mul, frame_deck, one_mul]
    exact coframes.frame_change i j p ⟨hi,hj⟩ r v
  connection i j p s u v hi hj hc hu hv := by
    simp only [map_mul, determinantCharacter_deck, one_mul]
    exact coframes.overlap i j p s u v ⟨hi,hj⟩ hc hu hv

theorem deckMap_atZero_change (i j : ChartIndex) (x : M) (hx : x ∈ cover i ∩ cover j) :
    (deckMap coframes).atZero.change i j x = deck V * coframes.fixed.slice.transition i j x := by
  rw [coframes.fixed_slice i j x hx]
  rfl

variable {A H : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [TopologicalSpace H]
  {smoothModel : ModelWithCorners ℝ A H} [ChartedSpace H M]
  {DetLine : Type*} [NormedAddCommGroup DetLine] [InnerProductSpace ℝ DetLine]

theorem deckMap_orientation (unitDet : UnitDetSection smoothModel (coframes.fixed.slice.map (frame V)) DetLine) :
    (deckMap coframes).PreservesOrientation unitDet unitDet := by
  intro i j x hi hj
  rw [deckMap_atZero_change coframes i j x ⟨hi,hj⟩, map_mul, frame_deck, one_mul,
    ← Cocycle.transition_map]
  exact unitDet.change i j x ⟨hi,hj⟩

theorem deckMap_normal (unitNormal : UnitNormal smoothModel (coframes.fixed.slice.map (frame V))) :
    (deckMap coframes).PreservesNormal unitNormal unitNormal := by
  intro i j x hi hj
  rw [deckMap_atZero_change coframes i j x ⟨hi,hj⟩, map_mul, frame_deck, one_mul,
    ← Cocycle.transition_map]
  exact unitNormal.change i j x ⟨hi,hj⟩

variable (base : M → ChartIndex) (hb : ∀ x, x ∈ cover (base x))

local notation "collarCore" => coframes.core base hb
local notation "sliceCore" => coframes.fixed.sliceCore base hb

theorem deckMap_onStrip (p : (collarCore).TotalSpace) :
    (deckMap coframes).onStrip base hb base hb p = coframes.act base hb p (deck V) := by
  let k := (show pinC V from p.snd)
  let i := base p.proj.2
  change (⟨p.proj, deck V * coframes.atlas.transition i i p.proj * k⟩ : (collarCore).TotalSpace) =
    ⟨p.proj, k * deck V⟩
  rw [coframes.atlas.transition_self i p.proj (hb _), mul_one, deck_central]

theorem deckMap_onSlice (p : (sliceCore).TotalSpace) :
    (deckMap coframes).onSlice base hb base hb p = coframes.fixed.sliceAct base hb p (deck V) := by
  let k := (show pinC V from p.snd)
  let i := base p.proj
  let x := (zeroTime coframes.width,p.proj)
  change (⟨p.proj, deck V * coframes.atlas.transition i i x * k⟩ : (sliceCore).TotalSpace) =
    ⟨p.proj, k * deck V⟩
  rw [coframes.atlas.transition_self i x (hb _), mul_one, deck_central]

end Wormholes.PinPlus.PinC.TimeDependentCoframes.StripMap
