module

public import Wormholes.PinCTimeReflection
public import Wormholes.PinCTimeGerm
public import Wormholes.PinCGerm

/-!
# Compositions of Pinᶜ reflections in a time-dependent atlas

The deck map on the tube is right multiplication by the central deck
element. Passage to the product germ identifies it and the reflection
with the two maps of the slice cylinder. Injectivity of that change of
coordinates transfers the equations for the identity and the twist to the original tube germ.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.Tube

open Wormholes.Spatial.Germ

variable {V M VectorSpace ChartIndex : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Nontrivial V] [FiniteDimensional ℝ V] [TopologicalSpace M]
  [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  {b : ℝ} {cover : ChartIndex → Set M}
  (c : Tube V VectorSpace cover b) (base : M → ChartIndex) (hb : ∀ x, x ∈ cover (base x))

local notation "collarCore" => c.core base hb
local notation "zeroSlice" => c.zeroSlice base hb
local notation "γ" => c.germ base hb

/-- The deck map for the original transition functions. -/
def tubeDeck : (collarCore).TotalSpace ≃ₜ (collarCore).TotalSpace :=
  bundleDeck c.atlas (fun i => (c.isOpen i).preimage continuous_snd)
    (base ∘ Prod.snd) (fun p => hb p.2) c.cont

local notation "Δ" => c.tubeDeck base hb

theorem tubeDeck_apply (p : (collarCore).TotalSpace) :
    Δ p = c.act base hb p (deck V) := rfl

theorem tubeDeck_zeroSlice (p : (collarCore).TotalSpace) : Δ p ∈ zeroSlice ↔ p ∈ zeroSlice := Iff.rfl

def tubeDeckGerm : Arrow zeroSlice zeroSlice := c.zeroSliceArrow base hb (Δ) (c.tubeDeck_zeroSlice base hb)

local notation "δ" => c.tubeDeckGerm base hb

theorem tubeDeckGerm_intertwine :
    (δ).trans (γ) = (γ).trans (deckGerm c.slice c.isOpen base hb c.sliceContinuous) :=
  c.germ_vertical base hb (Δ) (c.tubeDeck_zeroSlice base hb)
    (bundleDeck c.slice c.isOpen base hb c.sliceContinuous) (fun _ => rfl)
    (fun p => congrArg Prod.snd (c.toProduct_act base hb p (deck V)))

theorem transport_tubeDeckGerm :
    Arrow.transport (γ) (δ) = deckGerm c.slice c.isOpen base hb c.sliceContinuous := by
  rw [Arrow.transport, Arrow.assoc, tubeDeckGerm_intertwine, ← Arrow.assoc,
    Arrow.symm_trans_self, Arrow.refl_trans]

variable {E' H : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H] {smoothModel : ModelWithCorners ℝ E' H} [ChartedSpace H M]
  {DetLine : Type*} [NormedAddCommGroup DetLine] [InnerProductSpace ℝ DetLine]
  (unitVector : DetLine) (hd : ‖unitVector‖ = 1) (hL : Module.finrank ℝ DetLine = 1)
  (unitDet : UnitDetSection smoothModel (c.slice.map (frame V)) DetLine) (unitNormal : UnitNormal smoothModel
    (c.slice.map (frame V)))

local notation "reflectionMap" => c.reflect base hb unitVector hd hL unitDet unitNormal
local notation "bundleReflection" => bundleRho c.slice c.isOpen base hb c.sliceContinuous unitVector hd hL
  unitDet unitNormal
local notation "rhoGerm" => rhoGerm c.slice c.isOpen base hb c.sliceContinuous unitVector hd hL unitDet unitNormal

theorem reflect_zeroSlice (p : (collarCore).TotalSpace) : reflectionMap p ∈ zeroSlice ↔ p ∈ zeroSlice :=
  c.zeroSlice_iff_neg base hb (reflectionMap) (fun _ => rfl) p

def reflectGerm : Arrow zeroSlice zeroSlice :=
  c.zeroSliceArrow base hb (reflectionMap) (c.reflect_zeroSlice base hb unitVector hd hL unitDet unitNormal)

local notation "ρ" => c.reflectGerm base hb unitVector hd hL unitDet unitNormal
local notation "ρ₁" => c.reflectGerm base hb unitVector hd hL unitDet.opposite unitNormal
local notation "ρ₂" => c.reflectGerm base hb unitVector hd hL unitDet.opposite unitNormal.opposite

theorem reflectGerm_intertwine : (ρ).trans (γ) = (γ).trans (rhoGerm) :=
  c.germ_reflected base hb (reflectionMap) (c.reflect_zeroSlice base hb unitVector hd hL unitDet unitNormal)
    (bundleReflection)
    (fun _ => rfl) (fun p => congrArg Prod.snd (c.toProduct_reflect base hb unitVector hd hL unitDet unitNormal
      p))

theorem transport_reflectGerm : Arrow.transport (γ) (ρ) = rhoGerm := by
  rw [Arrow.transport, Arrow.assoc, reflectGerm_intertwine, ← Arrow.assoc,
    Arrow.symm_trans_self, Arrow.refl_trans]

theorem reflectGerm_both : ρ₂ = ρ := by
  apply Arrow.transport_injective (γ)
  rw [transport_reflectGerm, transport_reflectGerm, rhoGerm_both]

theorem reflectGerm_both_eq_id : (ρ).trans (ρ₂) = Arrow.refl zeroSlice := by
  apply Arrow.transport_injective (γ)
  rw [← Arrow.transport_trans, transport_reflectGerm, transport_reflectGerm,
    rhoGerm_both_eq_id, Arrow.transport_refl]

theorem reflectGerm_conjugate_eq_deck : (ρ).trans (ρ₁) = δ := by
  apply Arrow.transport_injective (γ)
  rw [← Arrow.transport_trans, transport_reflectGerm, transport_reflectGerm,
    rhoGerm_conjugate_eq_deck, transport_tubeDeckGerm]

theorem reflectGerm_vertical : (ρ).trans (δ) = ρ₁ := by
  apply Arrow.transport_injective (γ)
  rw [← Arrow.transport_trans, transport_reflectGerm, transport_tubeDeckGerm,
    rhoGerm_vertical, transport_reflectGerm]

end Wormholes.PinPlus.PinC.Tube
