module

public import Wormholes.PinPlusGerm

/-!
# Composing the lifts of the Hermitian structure on a germ of spacetime

Reversing the orientation and the normal for the second reflection
gives ρ_{B̄^∨} ∘ ρ_B = id. Reversing only the orientation gives the
other lift, and (ρ_{B̄}^∨)⁻¹ ∘ ρ_B is the nontrivial deck transformation θ_B.
These are equalities of germs along the slice at t = 0.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus

open scoped Manifold ContDiff

variable {VectorSpace ModelSpace M : Type*} [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  [TopologicalSpace M] [ChartedSpace ModelSpace M] {s : Set M}

open CliffordAlgebra

variable {V DetLine : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup DetLine] [InnerProductSpace ℝ DetLine]

local notation "C[" X "]" => CliffordAlgebra (form X)

variable [FiniteDimensional ℝ V]
  {ChartIndex : Type*} {cover : ChartIndex → Set M} {cocycle : Cocycle cover (V ≃ₗᵢ[ℝ] V)}

local notation "π₊" => pinProjection V


namespace PinAtlas

variable (pinAtlas : PinAtlas smoothModel cocycle) (ho : ∀ i, IsOpen (cover i)) (base : M → ChartIndex)
  (hb : ∀ x, x ∈ cover (base x))

local notation "pinCore" => pinAtlas.pinCore ho base hb

variable [FiniteDimensional ℝ DetLine] (unitVector : DetLine) (hd : ‖unitVector‖ = 1)
  (hL : Module.finrank ℝ DetLine = 1)
  (unitDet : UnitDetSection smoothModel cocycle DetLine) (unitNormal : UnitNormal smoothModel cocycle)


variable [Nontrivial V]

local notation "reflectionEquiv" => pinAtlas.rhoEquiv ho base hb unitVector hd hL unitDet unitNormal

open Wormholes.Spatial.Germ
open Wormholes.Spatial.Germ.Cylinder

local notation "Δ" => pinAtlas.deckEquiv ho base hb

local notation "A" => pinAtlas.rhoGerm ho base hb unitVector hd hL unitDet unitNormal
local notation "δ" => pinAtlas.deckGerm ho base hb

local notation "rhoGerm₁" => pinAtlas.rhoGerm ho base hb unitVector hd hL unitDet.opposite unitNormal
local notation "rhoGerm₂" => pinAtlas.rhoGerm ho base hb unitVector hd hL unitDet.opposite unitNormal.opposite

theorem rhoGerm_both : rhoGerm₂ = A := by
  rw [rhoGerm, rhoGerm, rhoEquiv_both]

theorem rhoGerm_one : pinAtlas.rhoGerm ho base hb unitVector hd hL unitDet unitNormal.opposite = rhoGerm₁ := by
  rw [rhoGerm, rhoGerm, rhoEquiv_one]

theorem rhoGerm_symm : (A).symm = A := by
  apply Arrow.mk_eq.mpr
  intro x _
  exact Filter.EventuallyEq.rfl

theorem rhoGerm_square : (A).trans (A) = Arrow.refl _ := by
  simpa only [pinAtlas.rhoGerm_symm ho base hb unitVector hd hL unitDet
    unitNormal] using (Arrow.self_trans_symm (A))

theorem rhoGerm_both_eq_id : (A).trans (rhoGerm₂) = Arrow.refl _ := by
  rw [rhoGerm_both, rhoGerm_square]

theorem rhoGerm_conjugate_eq_deck : (A).trans (rhoGerm₁) = δ := by
  have h : (reflectionEquiv).trans (pinAtlas.rhoEquiv ho base hb unitVector hd hL unitDet.opposite
    unitNormal) = Δ :=
    Homeomorph.ext (pinAtlas.extendRho_deck ho base hb unitVector hd hL unitDet unitNormal)
  rw [rhoGerm, rhoGerm, reflected_trans_reflected, h, deckGerm]

theorem rhoGerm_dual_eq_deck :
    (A).trans (pinAtlas.rhoGerm ho base hb unitVector hd hL unitDet unitNormal.opposite) = δ := by
  rw [rhoGerm_one, rhoGerm_conjugate_eq_deck]

theorem deckGerm_square : (δ).trans (δ) = Arrow.refl _ := by
  apply Arrow.mk_eq.mpr
  intro x _
  exact Filter.Eventually.of_forall fun y => Prod.ext rfl ((Δ).left_inv y.2)

theorem deckGerm_ne [Nonempty M] : δ ≠ Arrow.refl _ := by
  intro he
  let x : M := Classical.choice ‹Nonempty M›
  let p : (pinCore).TotalSpace := ⟨x, (1 : pinPlus V)⟩
  have h := pinAtlas.deckGerm_onSlice ho base hb p
  rw [he, Arrow.onSlice_refl] at h
  exact pinAtlas.deck_fixed_free ho base hb p ((zeroHomeomorph _).injective h.symm)

theorem rhoGerm_conjugate_ne [Nonempty M] : rhoGerm₁ ≠ A := by
  intro he
  have h := pinAtlas.rhoGerm_conjugate_eq_deck ho base hb unitVector hd hL unitDet unitNormal
  rw [he, rhoGerm_square] at h
  exact pinAtlas.deckGerm_ne ho base hb h.symm

theorem rhoGerm_vertical : (A).trans (δ) = rhoGerm₁ := by
  rw [← pinAtlas.rhoGerm_conjugate_eq_deck ho base hb unitVector hd hL unitDet unitNormal, ← Arrow.assoc,
    rhoGerm_square, Arrow.refl_trans]

theorem rhoGerm_transport {X : Type*} [TopologicalSpace X] {U₀ : Set X}
    (e : Arrow (zero (pinCore).TotalSpace) U₀) :
    (Arrow.transport e (A)).trans (Arrow.transport e (rhoGerm₂)) = Arrow.refl U₀ ∧
    (Arrow.transport e (A)).trans (Arrow.transport e (rhoGerm₁)) = Arrow.transport e (δ) := by
  rw [Arrow.transport_trans, Arrow.transport_trans, rhoGerm_both_eq_id,
    rhoGerm_conjugate_eq_deck, Arrow.transport_refl]
  exact ⟨rfl, rfl⟩

end PinAtlas

end Wormholes.PinPlus
