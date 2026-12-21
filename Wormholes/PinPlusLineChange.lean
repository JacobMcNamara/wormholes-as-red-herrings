module

public import Wormholes.PinPlusDeterminant
public import Wormholes.PinPlusDoubleCover

/-!
# Changing the auxiliary unit vector

An isometry of the auxiliary line transports the representation.
Keeping the target coordinates fixed while negating the chosen unit
vector instead multiplies a lift by the determinant of its projection.
This distinguishes the two operations for orientation-reversing maps.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus

open CliffordAlgebra

variable {V L : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]

local notation "C[" X "]" => CliffordAlgebra (form X)
local notation "StabilizedSpace" => Stabilized V L
local notation "i" => ι (form V)

variable [FiniteDimensional ℝ V]

variable (unitVector : L) (hd : ‖unitVector‖ = 1) (hL : Module.finrank ℝ L = 1)
local notation "π₊" => pinProjection V
local notation "ψ" => pinToSpin V unitVector hd

omit [FiniteDimensional ℝ V] in
theorem stabilize_line_change {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    (g : L ≃ₗᵢ[ℝ] M) (x : C[V]) :
    stabilizedClifford (LinearIsometryEquiv.refl ℝ V) g (stabilize V unitVector hd x) =
      stabilize V (g unitVector) (by rw [g.norm_map, hd]) x := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes, AlgEquiv.commutes, AlgHom.commutes]
  | ι n => rw [stabilize_ι, rho_natural, stabilize_ι]; rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy, map_mul]

local notation "ψ₋" => pinToSpin V (-unitVector) (Eq.trans (norm_neg unitVector) hd)

theorem pinToSpin_neg (x : pinPlus V) :
    (ψ₋ x).val = LinearMap.det (π₊ x).toLinearMap • (ψ x).val := by
  obtain ⟨x, hx⟩ := x
  unfold pinPlus at hx
  induction hx using Submonoid.closure_induction_left with
  | one =>
    change (ψ₋ 1).val = LinearMap.det (π₊ 1).toLinearMap • (ψ 1).val
    rw [map_one, map_one, map_one]
    change (1 : C[StabilizedSpace]) = LinearMap.det (LinearMap.id : V →ₗ[ℝ] V) • (1 : C[StabilizedSpace])
    rw [LinearMap.det_id, one_smul]
  | mul_left x hx y hy ih =>
    rcases hx with ⟨n, hn, rfl⟩
    let u : pinPlus V := ⟨y, hy⟩
    let t := reflectionLift n hn
    change (ψ₋ u).val = LinearMap.det (π₊ u).toLinearMap • (ψ u).val at ih
    change (ψ₋ (t * u)).val = LinearMap.det (π₊ (t * u)).toLinearMap • (ψ (t * u)).val
    have he : (ψ₋ t).val = -(ψ t).val := by
      rw [pinToSpin_val, pinToSpin_val]
      change stabilize V (-unitVector) _ (i n) = -stabilize V unitVector hd (i n)
      rw [stabilize_ι, stabilize_ι, rho_neg_det]
    have hp : LinearMap.det (π₊ t).toLinearMap = -1 := by
      rw [show π₊ t = _ from pinProjection_reflection n hn, hyperplane_det n hn]
    have hm : LinearMap.det (π₊ (t * u)).toLinearMap =
        LinearMap.det (π₊ t).toLinearMap * LinearMap.det (π₊ u).toLinearMap := by
      rw [map_mul]
      exact LinearMap.det_comp (π₊ t).toLinearMap (π₊ u).toLinearMap
    rw [hm, hp, map_mul, map_mul]
    change (ψ₋ t).val * (ψ₋ u).val = _ • ((ψ t).val * (ψ u).val)
    rw [he, ih, neg_mul, mul_smul_comm, neg_one_mul, neg_smul]

theorem pinToSpin_neg_even (x : pinPlus V) (hx : LinearMap.det (π₊ x).toLinearMap = 1) :
    ψ₋ x = ψ x := by
  apply Subtype.ext
  rw [pinToSpin_neg, hx, one_smul]

theorem pinToSpin_neg_odd [Nontrivial V] (x : pinPlus V)
    (hx : LinearMap.det (π₊ x).toLinearMap = -1) :
    ψ₋ x = ψ (pinDeck V * x) := by
  apply Subtype.ext
  rw [pinToSpin_neg, hx, neg_one_smul, map_mul]
  change _ = (ψ (pinDeck V)).val * (ψ x).val
  rw [pinToSpin_deck, neg_one_mul]

end Wormholes.PinPlus
