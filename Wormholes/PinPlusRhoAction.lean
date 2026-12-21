module

public import Wormholes.GeometricDoubleRhoAction
public import Wormholes.PinPlusGermUnique

/-!
# The equations for ρ in Pin⁺ frame coordinates

Assume the given action on the frame bundle is faithful and the
individual boundary isomorphisms have the indicated actions.
We compute the action of each composite appearing in the equations
for ρ. These are conditional statements about the given action.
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

local notation "m" => boundaryGeometry.carrier.map
local notation "conjugateBoundary" => bordisms.bar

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

local notation "rhoGerm" => pinAtlas.rhoGerm ho base hb unitVector hd hL unitDet unitNormal
local notation "rhoGerm₁" => pinAtlas.rhoGerm ho base hb unitVector hd hL unitDet.opposite unitNormal
local notation "rhoGerm₂" => pinAtlas.rhoGerm ho base hb unitVector hd hL unitDet.opposite unitNormal.opposite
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
  (hz : ∀ x, e₀ (boundaryGeometry.carrier.map (boundaryOps.twist A) x) = (pinAtlas.deckGerm ho base hb).onSlice
    (e₀ x))

variable (κ : boundaryOps.Iso A (bordisms.bar (bordisms.bar A))) (hκ : ∀ x, e₂ (boundaryGeometry.carrier.map
  κ x) = e₀ x)

include hi he hf hg hz hκ in
theorem pin_inverseDualCompRho :
    hermitianStructure.inverseDualCompRho A = boundaryOps.comp κ (boundaryOps.twist A) := by
  refine hermitianStructure.inverseDualCompRho_of_action A κ e₀ e₁ e₂ e₃ hi hκ he (rhoGerm).onSlice hf
    (rhoGerm₁).onSlice (δ).onSlice hg hz ?_
  intro x
  have h := congrArg Arrow.onSlice (pinAtlas.rhoGerm_conjugate_eq_deck ho base hb unitVector hd hL unitDet
    unitNormal)
  rw [Arrow.onSlice_trans] at h
  exact DFunLike.congr_fun h x

variable (commute : ∀ X, boundaryOps.Iso (bordisms.bar (hermitianStructure.dual X))
  (hermitianStructure.dual (bordisms.bar X)))
  (hk : ∀ x, e₃ (boundaryGeometry.carrier.map (hermitianStructure.inverseDualIso (commute (bordisms.bar A)))
    (boundaryGeometry.carrier.map (hermitianStructure.rho (hermitianStructure.dual (bordisms.bar A))) x)) =
      (pinAtlas.rhoGerm ho base hb unitVector hd hL unitDet.opposite unitNormal.opposite).onSlice (e₁ x))

include hi he hf hk hκ in
theorem pin_doubleRho : hermitianStructure.doubleRho commute A = κ := by
  refine hermitianStructure.doubleRho_of_action A κ e₀ e₁ e₂ e₃ hi hκ he (rhoGerm).onSlice hf commute
    (rhoGerm₂).onSlice hk ?_
  intro x
  have h := congrArg Arrow.onSlice (pinAtlas.rhoGerm_both_eq_id ho base hb unitVector hd hL unitDet unitNormal)
  rw [Arrow.onSlice_trans, Arrow.onSlice_refl] at h
  exact DFunLike.congr_fun h x

include hi he hf hg hz hk hκ in
theorem pin_twist :
    hermitianStructure.doubleRho commute A = boundaryOps.comp (hermitianStructure.inverseDualCompRho A)
      (boundaryOps.twist A) := by
  exact hermitianStructure.doubleRho_eq_comp_twist A κ commute
    (hermitianStructure.pin_inverseDualCompRho A pinAtlas ho base hb unitVector hd hL unitDet unitNormal e₀
      e₁ e₂ e₃ hi he hf hg hz κ hκ)
    (hermitianStructure.pin_doubleRho A pinAtlas ho base hb unitVector hd hL unitDet unitNormal e₀ e₁ e₂ e₃
      hi he hf κ hκ commute hk)

include hi he hf hg hz in
theorem pin_exchange (h : ∀ x, e₂ (m (boundaryOps.double A) x) = e₀ x) (v : bordisms.Hom A A) :
    boundaryOps.post (boundaryOps.exchange A) (bordisms.ketBordism A A v) = bordisms.ketBordism
      (conjugateBoundary A) (conjugateBoundary A) (conjugation.conj (bordisms.dag v)) :=
  hermitianStructure.exchange_of_twist_eq A
    (hermitianStructure.pin_inverseDualCompRho A pinAtlas ho base hb unitVector hd hL unitDet unitNormal e₀
      e₁ e₂ e₃ hi he hf hg hz (boundaryOps.double A) h) v

end Wormholes.Bordisms.HermitianStructure
