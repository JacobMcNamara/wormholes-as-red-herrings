module

public import Wormholes.PinCStripGerm
public import Wormholes.PinCStripNatural

/-!
# Naturality of the reflection identities under changes of strip coordinates

Restriction to a smaller strip or passage to a different atlas gives
a germ on the ambient total spaces. Both the reflection and the deck
map intertwine with these germs. The proofs use the full bundle maps,
so the equalities hold in neighborhoods of the slice.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus.PinC.TimeDependentCoframes

open Wormholes.Spatial.Germ
open Filter

variable {V M VectorSpace ChartIndex : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Nontrivial V] [FiniteDimensional ℝ V] [TopologicalSpace M]
  [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace] {b : ℝ} {cover : ChartIndex → Set M}

section Reflections

variable (coframes : TimeDependentCoframes V VectorSpace cover b) (base : M → ChartIndex) (hb : ∀ x,
  x ∈ cover (base x))

local notation "collarCore" => coframes.core base hb
local notation "zeroSlice" => coframes.zeroSlice base hb
local notation "γ" => coframes.germ base hb

def tubeDeck : (collarCore).TotalSpace ≃ₜ (collarCore).TotalSpace :=
  bundleDeck coframes.atlas (fun i => (coframes.isOpen i).preimage continuous_snd)
    (base ∘ Prod.snd) (fun p => hb p.2) coframes.cont

local notation "Δ" => coframes.tubeDeck base hb

theorem tubeDeck_apply (p : (collarCore).TotalSpace) : Δ p = coframes.act base hb p (deck V) := rfl

theorem tubeDeck_zeroSlice (p : (collarCore).TotalSpace) : Δ p ∈ zeroSlice ↔ p ∈ zeroSlice := Iff.rfl

def deckGerm : Arrow zeroSlice zeroSlice :=
  coframes.zeroSliceArrow base hb (Δ) (coframes.tubeDeck_zeroSlice base hb)

local notation "δ" => coframes.deckGerm base hb

theorem deckGerm_square : (δ).trans (δ) = Arrow.refl zeroSlice := by
  apply Arrow.mk_eq.mpr
  intro _ _
  exact Eventually.of_forall fun p => (Δ).symm_apply_apply p

theorem deckGerm_intertwine :
    (δ).trans (γ) = (γ).trans
      (PinC.deckGerm coframes.fixed.slice coframes.isOpen base hb coframes.fixed.sliceContinuous) := by
  apply Arrow.mk_eq.mpr
  intro _ _
  apply Eventually.of_forall
  intro p
  have he := congrArg Prod.snd (coframes.product_act base hb p (deck V))
  exact Prod.ext rfl he

variable {A H : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [TopologicalSpace H] {smoothModel : ModelWithCorners ℝ A H} [ChartedSpace H M]
  {DetLine : Type*} [NormedAddCommGroup DetLine] [InnerProductSpace ℝ DetLine]
  (unitVector : DetLine) (he : ‖unitVector‖ = 1) (hL : Module.finrank ℝ DetLine = 1)
  (unitDet : UnitDetSection smoothModel (coframes.fixed.slice.map (frame V)) DetLine)
  (unitNormal : UnitNormal smoothModel (coframes.fixed.slice.map (frame V)))

def reflectGerm : Arrow zeroSlice zeroSlice :=
  coframes.zeroSliceArrow base hb (coframes.reflect base hb unitVector he hL unitDet unitNormal)
    (coframes.reflect_zeroSlice base hb unitVector he hL unitDet unitNormal)

local notation "ρ" => coframes.reflectGerm base hb unitVector he hL unitDet unitNormal
local notation "ρ₁" => coframes.reflectGerm base hb unitVector he hL unitDet.opposite unitNormal
local notation "ρ₂" => coframes.reflectGerm base hb unitVector he hL unitDet.opposite unitNormal.opposite

theorem reflectGerm_intertwine :
    (ρ).trans (γ) = (γ).trans
      (rhoGerm coframes.fixed.slice coframes.isOpen base hb coframes.fixed.sliceContinuous unitVector he hL
        unitDet unitNormal) := by
  apply Arrow.mk_eq.mpr
  intro _ _
  apply Eventually.of_forall
  intro p
  have hp := congrArg Prod.snd (coframes.product_reflect base hb unitVector he hL unitDet unitNormal p)
  exact Prod.ext rfl hp

theorem reflectGerm_square : (ρ).trans (ρ) = Arrow.refl zeroSlice := by
  apply Arrow.mk_eq.mpr
  intro _ _
  exact Eventually.of_forall (coframes.reflect_square base hb unitVector he hL unitDet unitNormal)

theorem reflectGerm_both_eq_id : (ρ).trans (ρ₂) = Arrow.refl zeroSlice := by
  apply Arrow.mk_eq.mpr
  intro _ _
  exact Eventually.of_forall (coframes.reflect_both_eq_id base hb unitVector he hL unitDet unitNormal)

theorem reflectGerm_conjugate_eq_deck : (ρ).trans (ρ₁) = δ := by
  apply Arrow.mk_eq.mpr
  intro _ _
  exact Eventually.of_forall (coframes.reflect_conjugate_eq_deck base hb unitVector he hL unitDet unitNormal)

theorem reflectGerm_both : ρ₂ = ρ := by
  have hr := coframes.reflectGerm_both_eq_id base hb unitVector he hL unitDet unitNormal
  have hs := coframes.reflectGerm_square base hb unitVector he hL unitDet unitNormal
  calc
    ρ₂ = ((ρ).trans (ρ)).trans (ρ₂) := by rw [hs, Arrow.refl_trans]
    _ = ρ := by rw [Arrow.assoc, hr, Arrow.trans_refl]

theorem reflectGerm_vertical : (ρ).trans (δ) = ρ₁ := by
  rw [← coframes.reflectGerm_conjugate_eq_deck base hb unitVector he hL unitDet unitNormal, ← Arrow.assoc,
    reflectGerm_square, Arrow.refl_trans]

end Reflections

namespace StripMap

variable {M' E' J' : Type*} [TopologicalSpace M'] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {b' : ℝ} {U' : J' → Set M'} {coframes : TimeDependentCoframes V VectorSpace cover b} {coframes' :
    TimeDependentCoframes V E' U' b'}
  {h : b ≤ b'} {f : M → M'} (d : StripMap coframes coframes' h f)
  (base : M → ChartIndex) (hb : ∀ x, x ∈ cover (base x))
  (base' : M' → J') (hb' : ∀ y, y ∈ U' (base' y)) (hf : IsHomeomorph f)

local notation "P" => Map.partialHomeomorph (d.germMap base hb base' hb' hf)
local notation "mapOfGerms" => d.germ base hb base' hb' hf

theorem germ_deck :
    (coframes.deckGerm base hb).trans (mapOfGerms) = (mapOfGerms).trans (coframes'.deckGerm base' hb') := by
  apply Arrow.mk_eq.mpr
  intro _ _
  apply Eventually.of_forall
  intro p
  change P (coframes.act base hb p (deck V)) = coframes'.act base' hb' (P p) (deck V)
  rw [germMap_apply, germMap_apply, onStrip_act]

variable {A H A' H' : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup A'] [NormedSpace ℝ A']
  [TopologicalSpace H] [TopologicalSpace H'] {smoothModel : ModelWithCorners ℝ A H}
  {smoothModel' : ModelWithCorners ℝ A' H'} [ChartedSpace H M] [ChartedSpace H' M']
  {DetLine : Type*} [NormedAddCommGroup DetLine] [InnerProductSpace ℝ DetLine]
  (unitVector : DetLine) (he : ‖unitVector‖ = 1) (hL : Module.finrank ℝ DetLine = 1)
  (unitDet : UnitDetSection smoothModel (coframes.fixed.slice.map (frame V)) DetLine)
  (unitNormal : UnitNormal smoothModel (coframes.fixed.slice.map (frame V)))
  (unitDet' : UnitDetSection smoothModel' (coframes'.fixed.slice.map (frame V)) DetLine)
  (unitNormal' : UnitNormal smoothModel' (coframes'.fixed.slice.map (frame V)))

theorem germ_reflect (ho : d.PreservesOrientation unitDet unitDet')
    (hn : d.PreservesNormal unitNormal unitNormal') :
    (coframes.reflectGerm base hb unitVector he hL unitDet unitNormal).trans (mapOfGerms) =
      (mapOfGerms).trans (coframes'.reflectGerm base' hb' unitVector he hL unitDet' unitNormal') := by
  apply Arrow.mk_eq.mpr
  intro _ _
  apply Eventually.of_forall
  intro p
  change P (coframes.reflect base hb unitVector he hL unitDet unitNormal p) = coframes'.reflect base' hb'
    unitVector he hL unitDet' unitNormal' (P p)
  rw [germMap_apply, germMap_apply]
  exact d.onStrip_reflect base hb base' hb' unitVector he hL unitDet unitNormal unitDet' unitNormal' ho hn p

end StripMap

end Wormholes.PinPlus.PinC.TimeDependentCoframes
