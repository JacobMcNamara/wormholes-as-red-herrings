module

public import Wormholes.PinPlusSignedNormal
public import Wormholes.PinPlusFaithful
public import Wormholes.PinC

/-!
# Stabilization of the signed normal in the presence of a circle factor

The sign of the determinant section can be placed on the normal or on
the three auxiliary axes. Both give the same spin lift. Injectivity of
stabilization identifies the Pin element, and the common central sign
determines exactly which pairs represent its image in the quotient.
-/

public section

namespace Wormholes.PinPlus

open CliffordAlgebra

variable {VectorSpace ModelSpace M : Type*} [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  [TopologicalSpace ModelSpace] {smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace}
  [TopologicalSpace M] [ChartedSpace ModelSpace M]
  {V DetLine : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup DetLine] [InnerProductSpace ℝ DetLine]
  {ChartIndex : Type*} {cover : ChartIndex → Set M} {cocycle : Cocycle cover (V ≃ₗᵢ[ℝ] V)}
  (unitVector : DetLine) (hd : ‖unitVector‖ = 1) (hL : Module.finrank ℝ DetLine = 1)
  (unitDet : UnitDetSection smoothModel cocycle DetLine) (unitNormal : UnitNormal smoothModel cocycle)
  (i : ChartIndex) (x : M) (hx : x ∈ cover i)

include hd hL hx in
theorem unitDet_coord_cases : unitDet.coord i x = unitVector ∨ unitDet.coord i x = -unitVector := by
  have hd0 : unitVector ≠ 0 := norm_ne_zero_iff.mp (hd.symm ▸ one_ne_zero)
  obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_ne_zero' unitVector hd0).mp hL (unitDet.coord i x)
  have hu := unitDet.unit i x hx
  rw [← hr, norm_smul, hd, mul_one, Real.norm_eq_abs] at hu
  rw [← hr]
  rcases (abs_eq zero_le_one).mp hu with h | h
  · left
    rw [h, one_smul]
  · right
    rw [h, neg_one_smul]

local notation "q₀" => reflectionLift (signedCoord unitVector unitDet unitNormal i x)
  (signedCoord_unit unitVector hd hL unitDet unitNormal i x hx)
local notation "ψ" => pinToSpin V unitVector hd

theorem pinToSpin_signedCoord : ψ q₀ = localRho unitNormal unitDet i x := by
  apply Subtype.ext
  rw [pinToSpin_val, localRho_val unitNormal unitDet i x hx]
  change stabilize V unitVector hd (ι (form V) (signedCoord unitVector unitDet unitNormal i x)) = _
  rw [stabilize_ι]
  rcases unitDet_coord_cases unitVector hd hL unitDet i x hx with h | h
  · rw [signedCoord_pos unitVector hd unitDet unitNormal i x h, h]
  · rw [signedCoord_neg unitVector hd unitDet unitNormal i x h, h, rho_neg_normal, rho_neg_det]

namespace PinC

variable [Nontrivial V]

theorem incl_signedCoord_iff (q : pinPlus V) :
    incl V q = incl V q₀ ↔ ψ q = localRho unitNormal unitDet i x := by
  rw [← pinToSpin_signedCoord unitVector hd hL unitDet unitNormal i x hx, incl_injective.eq_iff,
    (pinToSpin_injective unitVector hd).eq_iff]

theorem signedCoord_iff (u : pinC V) :
    u = incl V q₀ ↔ ∃ q, u = incl V q ∧ ψ q = localRho unitNormal unitDet i x := by
  constructor
  · exact fun h => ⟨q₀, h, pinToSpin_signedCoord unitVector hd hL unitDet unitNormal i x hx⟩
  · rintro ⟨q, rfl, h⟩
    exact (incl_signedCoord_iff unitVector hd hL unitDet unitNormal i x hx q).mpr h

theorem mk_signedCoord_iff (p : pinPlus V) (z : Circle) :
    mk V (p, z) = incl V q₀ ↔
      (ψ p = localRho unitNormal unitDet i x ∧ z = 1) ∨
      (ψ (p * pinDeck V) = localRho unitNormal unitDet i x ∧ z = -1) := by
  rw [incl_apply, mk_eq_iff, Prod.mk_mul_mk, one_mul, Prod.mk.injEq, Prod.mk.injEq,
    ← pinToSpin_signedCoord unitVector hd hL unitDet unitNormal i x hx,
      (pinToSpin_injective unitVector hd).eq_iff,
    (pinToSpin_injective unitVector hd).eq_iff]
  have he : p = q₀ * pinDeck V ↔ p * pinDeck V = q₀ := by
    constructor
    · intro h
      rw [h, mul_assoc, pinDeck_square, mul_one]
    · intro h
      rw [← h, mul_assoc, pinDeck_square, mul_one]
  rw [he]

end PinC

end Wormholes.PinPlus
