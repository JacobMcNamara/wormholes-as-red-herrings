module

public import Wormholes.PinPlusGermUnique

/-!
# The two sheets on the slice at time zero of the product collar

The collar projection preserves time. At time zero every frame has a
lift, and the two lifts are interchanged by the central deck germ.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinAtlas

open Wormholes.Spatial.Germ
open Wormholes.Spatial.Germ.Cylinder

variable {VectorSpace ModelSpace M : Type*} [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  [TopologicalSpace M] [ChartedSpace ModelSpace M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ChartIndex : Type*} {cover : ChartIndex → Set M} {cocycle : Cocycle cover (V ≃ₗᵢ[ℝ] V)}
  (pinAtlas : PinAtlas smoothModel cocycle) (ho : ∀ i, IsOpen (cover i)) (base : M → ChartIndex) (hb : ∀ x,
    x ∈ cover (base x))
  [Nontrivial V]

local notation "pinCore" => pinAtlas.pinCore ho base hb
local notation "frameCore" => pinAtlas.frameCore ho base hb
local notation "atlasAction" => pinAtlas.lifts.act ho base hb pinAtlas.continuous
local notation "π" => pinAtlas.project ho base hb
local notation "frameProjection" => pinAtlas.frameProjection ho base hb
local notation "δ" => pinAtlas.deckGerm ho base hb

private theorem project_fiber (p q : (pinCore).TotalSpace) :
    π q = π p ↔ q = p ∨ q = atlasAction p (pinDeck V) := by
  constructor
  · intro he
    obtain ⟨u, _, h⟩ := pinAtlas.project_two ho base hb (π p)
    have hq := (h q).mp he
    rcases (h p).mp rfl with hp | hp
    · rw [hp]
      exact hq
    · rw [hp, Cocycle.act_mul, pinDeck_square, Cocycle.act_one]
      exact hq.symm
  · rintro (rfl | rfl)
    · rfl
    · exact pinAtlas.project_deck ho base hb p

theorem frameProjection_onSlice_two (p q : zero (pinCore).TotalSpace) :
    (frameProjection).proj q.val = (frameProjection).proj p.val ↔ q = p ∨ q = (δ).onSlice p := by
  obtain ⟨p, rfl⟩ := (zeroHomeomorph _).surjective p
  obtain ⟨q, rfl⟩ := (zeroHomeomorph _).surjective q
  rw [deckGerm_onSlice, (zeroHomeomorph _).injective.eq_iff,
    (zeroHomeomorph _).injective.eq_iff, ← project_fiber]
  change ((0 : ℝ), π q) = (0, π p) ↔ π q = π p
  exact ⟨fun h => congrArg Prod.snd h, fun h => Prod.ext rfl h⟩

theorem deckGerm_onSlice_ne (p : zero (pinCore).TotalSpace) : (δ).onSlice p ≠ p := by
  obtain ⟨p, rfl⟩ := (zeroHomeomorph _).surjective p
  rw [deckGerm_onSlice]
  exact (zeroHomeomorph _).injective.ne (pinAtlas.deck_fixed_free ho base hb p)

theorem frameProjection_onSlice_surj :
    ∀ x ∈ zero (frameCore).TotalSpace, ∃ p ∈ zero (pinCore).TotalSpace, (frameProjection).proj p = x := by
  rintro ⟨t, x⟩ hx
  obtain ⟨p, rfl⟩ := pinAtlas.project_surjective ho base hb x
  exact ⟨(t, p), hx, rfl⟩

theorem frameProjection_open : IsOpenMap (frameProjection).proj :=
  IsOpenMap.id.prodMap (pinAtlas.project_covering ho base hb).isOpenMap

end Wormholes.PinPlus.PinAtlas
