module

public import Wormholes.PinPlusDoubleCover
public import Wormholes.PinPlusSpinFiber
public import Wormholes.PinPlusDeterminant

/-!
# The Pin⁺ group as the pullback of the stabilized spin action

Given an orthogonal map on the original space and a spin lift of its
sum with three copies of the determinant, recover the unique positive
Pin element with both of those prescribed projections.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus

open CliffordAlgebra

variable {V L : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]

local notation "C[" X "]" => CliffordAlgebra (form X)
local notation "StabilizedSpace" => Stabilized V L
local notation "j" => ι (form (Stabilized V L))

variable [FiniteDimensional ℝ V]

variable (unitVector : L) (hd : ‖unitVector‖ = 1) (hL : Module.finrank ℝ L = 1)
local notation "π₊" => pinProjection V
local notation "ψ" => pinToSpin V unitVector hd

def coversBlock (f : V ≃ₗᵢ[ℝ] V) (y : spinGroup (form StabilizedSpace)) : Prop :=
  ∀ z : StabilizedSpace, y.val * j z * reverse y.val =
    j (left (f z.ofLp.1) + right (LinearMap.det f.toLinearMap • z.ofLp.2))

include hL in
theorem coversBlock_pin (x : pinPlus V) :
    coversBlock (π₊ x) (ψ x) :=
  stabilize_action unitVector hd hL x

variable [Nontrivial V]

include hL hd in
theorem pinToSpin_pullback (f : V ≃ₗᵢ[ℝ] V) (y : spinGroup (form StabilizedSpace)) :
    coversBlock f y ↔ ∃! x : pinPlus V, π₊ x = f ∧ ψ x = y := by
  constructor
  · intro hy
    have : FiniteDimensional ℝ L := Module.finite_of_finrank_pos (by rw [hL]; norm_num)
    obtain ⟨u, rfl⟩ := pinProjection_surjective f
    have he : y.val = (ψ u).val ∨ y.val = -(ψ u).val :=
      spin_fiber y (ψ u) (fun z => (hy z).trans (coversBlock_pin unitVector hd hL u z).symm)
    have hex : ∃ x : pinPlus V, π₊ x = π₊ u ∧ ψ x = y := by
      rcases he with he | he
      · exact ⟨u, rfl, Subtype.ext he.symm⟩
      · refine ⟨pinDeck V * u, by rw [map_mul, pinProjection_deck, one_mul], ?_⟩
        rw [map_mul]
        apply Subtype.ext
        change (ψ (pinDeck V)).val * (ψ u).val = y.val
        rw [pinToSpin_deck, neg_one_mul, he]
    obtain ⟨x, hx⟩ := hex
    exact ⟨x, hx, fun a ha => pinToSpin_injective unitVector hd (ha.2.trans hx.2.symm)⟩
  · rintro ⟨x, ⟨rfl, rfl⟩, _⟩
    exact coversBlock_pin unitVector hd hL x

end Wormholes.PinPlus
