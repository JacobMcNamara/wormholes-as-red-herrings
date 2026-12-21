module

public import Wormholes.PinCAction
public import Wormholes.PinCCover

/-!
# Compositions of Pinᶜ lifts on germs of collars

Here the time coordinate also changes sign. The central involution
is a vertical map of the coupled cover.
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
  {ChartIndex : Type*} {cover : ChartIndex → Set M} {cocycle₁ : Cocycle cover (V ≃ₗᵢ[ℝ] V)}

local notation "π₊" => pinProjection V


variable [Nontrivial V] (cocycle₂ : Cocycle cover (pinC V))
variable (ho : ∀ i, IsOpen (cover i)) (base : M → ChartIndex) (hb : ∀ x, x ∈ cover (base x))
  (hc : ∀ i j, ContinuousOn (cocycle₂.transition i j) (cover i ∩ cover j))

variable (unitVector : DetLine) (hd : ‖unitVector‖ = 1) (hL : Module.finrank ℝ DetLine = 1)
  (unitDet : UnitDetSection smoothModel (cocycle₂.map (frame V)) DetLine) (unitNormal : UnitNormal smoothModel
    (cocycle₂.map (frame V)))

local notation "bundleCore" => cocycle₂.core ho base hb hc
local notation "Δ" => bundleDeck cocycle₂ ho base hb hc

local notation "bundleReflection" => bundleRho cocycle₂ ho base hb hc unitVector hd hL unitDet unitNormal


open Wormholes.Spatial.Germ
open Wormholes.Spatial.Germ.Cylinder

local notation "δ" => deckGerm cocycle₂ ho base hb hc

def rhoGerm : Arrow (zero (bundleCore).TotalSpace) (zero (bundleCore).TotalSpace) := reflected (bundleReflection)


local notation "A" => rhoGerm cocycle₂ ho base hb hc unitVector hd hL unitDet unitNormal
local notation "rhoGerm₁" => rhoGerm cocycle₂ ho base hb hc unitVector hd hL unitDet.opposite unitNormal
local notation "rhoGerm₂" => rhoGerm cocycle₂ ho base hb hc unitVector hd hL unitDet.opposite unitNormal.opposite

theorem rhoGerm_onSlice (p : (bundleCore).TotalSpace) :
    (A).onSlice (zeroHomeomorph _ p) = zeroHomeomorph _ (bundleReflection p) := reflected_onSlice
      (bundleReflection) p

theorem rhoGerm_both : rhoGerm₂ = A :=
  congrArg reflected (Homeomorph.ext (bundleRho_both cocycle₂ ho base hb hc unitVector hd hL unitDet unitNormal))

theorem rhoGerm_both_eq_id : (A).trans (rhoGerm₂) = Arrow.refl _ := by
  have h : (bundleReflection).trans (bundleRho cocycle₂ ho base hb hc unitVector hd hL unitDet.opposite
    unitNormal.opposite) =
      Homeomorph.refl _ := Homeomorph.ext (bundleRho_both_eq_id cocycle₂ ho base hb hc unitVector hd hL
        unitDet unitNormal)
  rw [rhoGerm, rhoGerm, reflected_trans_reflected, h, vertical_refl]

theorem rhoGerm_conjugate_eq_deck : (A).trans (rhoGerm₁) = δ := by
  have h : (bundleReflection).trans (bundleRho cocycle₂ ho base hb hc unitVector hd hL unitDet.opposite
    unitNormal) = Δ :=
    Homeomorph.ext (bundleRho_conjugate_eq_deck cocycle₂ ho base hb hc unitVector hd hL unitDet unitNormal)
  rw [rhoGerm, rhoGerm, reflected_trans_reflected, h, deckGerm]

theorem rhoGerm_vertical : (A).trans (δ) = rhoGerm₁ := by
  have h := rhoGerm_both_eq_id cocycle₂ ho base hb hc unitVector hd hL unitDet unitNormal
  rw [rhoGerm_both] at h
  rw [← rhoGerm_conjugate_eq_deck cocycle₂ ho base hb hc unitVector hd hL unitDet unitNormal, ← Arrow.assoc,
    h, Arrow.refl_trans]

theorem rhoGerm_transport {X : Type*} [TopologicalSpace X] {U₀ : Set X}
    (e : Arrow (zero (bundleCore).TotalSpace) U₀) :
    (Arrow.transport e (A)).trans (Arrow.transport e (rhoGerm₂)) = Arrow.refl U₀ ∧
    (Arrow.transport e (A)).trans (Arrow.transport e (rhoGerm₁)) = Arrow.transport e (δ) := by
  rw [Arrow.transport_trans, Arrow.transport_trans, rhoGerm_both_eq_id,
    rhoGerm_conjugate_eq_deck, Arrow.transport_refl]
  exact ⟨rfl, rfl⟩

end Wormholes.PinPlus.PinC
