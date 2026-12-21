module

public import Wormholes.PinPlusRhoAction

/-!
# The twist on lifted frames

We work in coordinates on the Pin⁺ bundle, where κ : A → Ā̄ acts
by the identity. The composite (ρ_{Ā}^∨)⁻¹ ∘ ρ_A acts by the
nontrivial deck transformation. It fixes the underlying orthonormal
frame and exchanges its two lifts. This gives the twist in the
Pin⁺ convention for (3.19).
-/

@[expose] public noncomputable section

namespace Wormholes.Bordisms.HermitianStructure

universe w u v r i a

open TracePairingData

variable {Closed : Type u} {Obj : Type v} [Star Closed] [CommMonoid Closed]
  [TopologicalSpace Closed] {bordisms : Bordisms.{u,v,r} Closed Obj} {cylinders : bordisms.Cylinders}
  {ht : cylinders.Thermal} {conjugation : Conjugation cylinders} {boundaryOps : BoundaryOps.{i}
    (cylinders.ketBordisms ht conjugation)}
  {boundaryGeometry : boundaryOps.BoundaryGeometry.{a}} (hermitianStructure :
    HermitianStructure boundaryGeometry) (A : Obj)

local notation "C" => boundaryGeometry.carrier.carrier
local notation "m" => boundaryGeometry.carrier.map

open PinPlus Spatial.Germ Spatial.Germ.Cylinder

variable {V DetLine X H₀ E₀ : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Nontrivial V] [NormedAddCommGroup DetLine] [InnerProductSpace ℝ DetLine]
  [FiniteDimensional ℝ DetLine] [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [TopologicalSpace H₀] {smoothModel : ModelWithCorners ℝ E₀ H₀}
  [TopologicalSpace X] [ChartedSpace H₀ X]
  {Ix : Type*} {U : Ix → Set X} {cocycle : Cocycle U (V ≃ₗᵢ[ℝ] V)}
  (pinAtlas : PinAtlas smoothModel cocycle) (ho : ∀ j, IsOpen (U j)) (base : X → Ix) (hb : ∀ x, x ∈ U (base x))
  (unitVector : DetLine) (hd : ‖unitVector‖ = 1) (hL : Module.finrank ℝ DetLine = 1)
  (unitDet : UnitDetSection smoothModel cocycle DetLine) (unitNormal : UnitNormal smoothModel cocycle)

local notation "δ" => pinAtlas.deckGerm ho base hb

variable (e₀ : boundaryGeometry.carrier.carrier A → zero (pinAtlas.pinCore ho base hb).TotalSpace)
  (e₁ : boundaryGeometry.carrier.carrier (hermitianStructure.dual (bordisms.bar A)) →
    zero (pinAtlas.pinCore ho base hb).TotalSpace)
  (e₂ : boundaryGeometry.carrier.carrier (bordisms.bar (bordisms.bar A)) → zero (pinAtlas.pinCore ho base
    hb).TotalSpace)
  (e₃ : boundaryGeometry.carrier.carrier (hermitianStructure.dual (hermitianStructure.dual (bordisms.bar
    (bordisms.bar A)))) → zero (pinAtlas.pinCore ho base hb).TotalSpace)
  (hi : Function.Injective e₂)
  (he : ∀ x, e₃ (boundaryGeometry.carrier.map (hermitianStructure.eta (bordisms.bar (bordisms.bar A))) x) = e₂ x)
  (hf : ∀ x, e₁ (boundaryGeometry.carrier.map (hermitianStructure.rho A) x) =
    (pinAtlas.rhoGerm ho base hb unitVector hd hL unitDet unitNormal).onSlice (e₀ x))
  (hg : ∀ x, e₃ (boundaryGeometry.carrier.map (hermitianStructure.inverseDualIso (hermitianStructure.rho
    (bordisms.bar A))) x) =
    (pinAtlas.rhoGerm ho base hb unitVector hd hL unitDet.opposite unitNormal).onSlice (e₁ x))
variable (κ : boundaryOps.Iso A (bordisms.bar (bordisms.bar A))) (hκ : ∀ x, e₂ (boundaryGeometry.carrier.map
  κ x) = e₀ x)
  (commute : ∀ X, boundaryOps.Iso (bordisms.bar (hermitianStructure.dual X)) (hermitianStructure.dual
    (bordisms.bar X)))
  (hk : ∀ x, e₃ (boundaryGeometry.carrier.map (hermitianStructure.inverseDualIso (commute (bordisms.bar A)))
    (boundaryGeometry.carrier.map (hermitianStructure.rho (hermitianStructure.dual (bordisms.bar A))) x)) =
      (pinAtlas.rhoGerm ho base hb unitVector hd hL unitDet.opposite unitNormal.opposite).onSlice (e₁ x))

include he hf hg in
theorem pin_inverseDualCompRho_onSlice (x : C A) : e₂ (m (hermitianStructure.inverseDualCompRho A) x) =
    (δ).onSlice (e₀ x) := by
  rw [← he (m (hermitianStructure.inverseDualCompRho A)
    x), ← boundaryGeometry.carrier.comp, ← hermitianStructure.rho_dual, boundaryGeometry.carrier.comp, hg, hf]
  have h := congrArg Arrow.onSlice (pinAtlas.rhoGerm_conjugate_eq_deck ho base hb unitVector hd hL unitDet
    unitNormal)
  rw [Arrow.onSlice_trans] at h
  exact DFunLike.congr_fun h _

include he hf hg hκ in
theorem pin_inverseDualCompRho_ne [Nonempty (boundaryGeometry.carrier.carrier A)] :
    hermitianStructure.inverseDualCompRho A ≠ κ := by
  intro eq
  let x := Classical.choice ‹Nonempty (boundaryGeometry.carrier.carrier A)›
  have hx := hermitianStructure.pin_inverseDualCompRho_onSlice A pinAtlas ho base hb unitVector hd hL unitDet
    unitNormal e₀ e₁ e₂ e₃ he hf hg x
  rw [eq, hκ] at hx
  obtain ⟨p, hp⟩ := (zeroHomeomorph _).surjective (e₀ x)
  rw [← hp, pinAtlas.deckGerm_onSlice ho base hb p] at hx
  exact pinAtlas.deck_fixed_free ho base hb p ((zeroHomeomorph _).injective hx.symm)

include hi he hf hg hκ hk in
theorem pin_twist_iff :
    hermitianStructure.doubleRho commute A = boundaryOps.comp (hermitianStructure.inverseDualCompRho A)
      (boundaryOps.twist A) ↔
      ∀ x, e₀ (m (boundaryOps.twist A) x) = (δ).onSlice (e₀ x) := by
  constructor
  · intro ht' x
    have hr := hermitianStructure.pin_doubleRho A pinAtlas ho base hb unitVector hd hL unitDet unitNormal
      e₀ e₁ e₂ e₃ hi he hf κ hκ commute hk
    have hx := hκ x
    rw [← hr, ht', boundaryGeometry.carrier.comp,
      hermitianStructure.pin_inverseDualCompRho_onSlice A pinAtlas ho base hb unitVector hd hL unitDet
        unitNormal e₀ e₁ e₂ e₃ he hf hg] at hx
    have hs := congrArg Arrow.onSlice (pinAtlas.deckGerm_square ho base hb)
    rw [Arrow.onSlice_trans, Arrow.onSlice_refl] at hs
    apply (δ).onSlice.injective
    exact hx.trans (DFunLike.congr_fun hs (e₀ x)).symm
  · intro hz
    exact hermitianStructure.pin_twist A pinAtlas ho base hb unitVector hd hL unitDet unitNormal e₀ e₁ e₂
      e₃ hi he hf hg hz κ hκ commute hk

end Wormholes.Bordisms.HermitianStructure
