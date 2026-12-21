module

public import Wormholes.PinCBundle
public import Wormholes.GermCylinderLift
public import Wormholes.GermDoubleCover

/-!
# The Pinᶜ double cover on a product collar

The base of the covering retains both an orthogonal frame and a unit
line frame. At the zero slice the two lifts differ by the common
central sign. The deck transformation fixes the collar parameter.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC

open Wormholes.Spatial.Germ
open Wormholes.Spatial.Germ.Cylinder

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Nontrivial V] [FiniteDimensional ℝ V]
  {M ChartIndex : Type*} [TopologicalSpace M] {cover : ChartIndex → Set M}
  (cocycle : Cocycle cover (pinC V)) (ho : ∀ i, IsOpen (cover i)) (base : M → ChartIndex) (hb : ∀ x,
    x ∈ cover (base x))
  (hc : ∀ i j, ContinuousOn (cocycle.transition i j) (cover i ∩ cover j))

local notation "bundleCore" => cocycle.core ho base hb hc
local notation "projectedCore" => projectCore cocycle ho base hb hc
local notation "bundleAction" => cocycle.act ho base hb hc
local notation "π" => bundleProject cocycle ho base hb hc
local notation "Δ" => bundleDeck cocycle ho base hb hc

/-- The projection to the joint frame and line bundle, leaving time unchanged. -/
def frameProjection : Projection (zero (bundleCore).TotalSpace) (zero (projectedCore).TotalSpace) :=
  projection (π) (bundleProject_continuous cocycle ho base hb hc)

def baseProjection : Projection (zero (projectedCore).TotalSpace) (zero M) :=
  projection (projectedCore).proj (projectedCore).continuous_proj

def deckGerm : Arrow (zero (bundleCore).TotalSpace) (zero (bundleCore).TotalSpace) := vertical (Δ)

local notation "frameProjection" => frameProjection cocycle ho base hb hc
local notation "δ" => deckGerm cocycle ho base hb hc

theorem frameProjection_local : IsLocallyInjective (frameProjection).proj :=
  projection_locallyInjective (π) _
    (bundleProject_covering cocycle ho base hb hc).isLocalHomeomorph.isLocallyInjective

theorem frameProjection_open : IsOpenMap (frameProjection).proj :=
  IsOpenMap.id.prodMap (bundleProject_covering cocycle ho base hb hc).isOpenMap

theorem deckGerm_lifts : (δ).Lifts (frameProjection) (frameProjection) (Arrow.refl _) := by
  rw [← vertical_refl]
  exact vertical_lifts _ _ _ _ _ _ (bundleProject_deck cocycle ho base hb hc)

theorem deckGerm_onSlice (p : (bundleCore).TotalSpace) :
    (δ).onSlice (zeroHomeomorph _ p) = zeroHomeomorph _ (bundleAction p (deck V)) :=
  vertical_onSlice (Δ) p

theorem deckGerm_onSlice_ne (p : zero (bundleCore).TotalSpace) : (δ).onSlice p ≠ p := by
  obtain ⟨p, rfl⟩ := (zeroHomeomorph _).surjective p
  rw [deckGerm_onSlice]
  exact (zeroHomeomorph _).injective.ne (deck_fixed_free cocycle ho base hb hc p)

theorem frameProjection_onSlice_surj :
    ∀ x ∈ zero (projectedCore).TotalSpace, ∃ p ∈ zero (bundleCore).TotalSpace, (frameProjection).proj p = x := by
  rintro ⟨t, x⟩ hx
  obtain ⟨p, rfl⟩ := bundleProject_surjective cocycle ho base hb hc x
  exact ⟨(t, p), hx, rfl⟩

theorem frameProjection_onSlice_two (p q : zero (bundleCore).TotalSpace) :
    (frameProjection).proj q.val = (frameProjection).proj p.val ↔ q = p ∨ q = (δ).onSlice p := by
  obtain ⟨p, rfl⟩ := (zeroHomeomorph _).surjective p
  obtain ⟨q, rfl⟩ := (zeroHomeomorph _).surjective q
  rw [deckGerm_onSlice, (zeroHomeomorph _).injective.eq_iff,
    (zeroHomeomorph _).injective.eq_iff, ← bundleProject_fiber]
  change ((0 : ℝ), π q) = (0, π p) ↔ π q = π p
  exact ⟨fun h => congrArg Prod.snd h, fun h => Prod.ext rfl h⟩

/-- The underlying cover of the joint frame and line collar, independent
of choices of orientation and normal. -/
def collarCover : DoubleCover where
  total := { space := ℝ × (bundleCore).TotalSpace, slice := zero (bundleCore).TotalSpace }
  base := { space := ℝ × (projectedCore).TotalSpace, slice := zero (projectedCore).TotalSpace }
  proj := frameProjection
  openMap := frameProjection_open cocycle ho base hb hc
  surj := frameProjection_onSlice_surj cocycle ho base hb hc
  loc := frameProjection_local cocycle ho base hb hc
  deck := δ
  overId := deckGerm_lifts cocycle ho base hb hc
  free := deckGerm_onSlice_ne cocycle ho base hb hc
  two := frameProjection_onSlice_two cocycle ho base hb hc

end Wormholes.PinPlus.PinC
