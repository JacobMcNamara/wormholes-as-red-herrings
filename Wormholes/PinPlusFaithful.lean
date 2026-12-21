module

public import Wormholes.PinPlusInclusion
public import Wormholes.PinPlusLift
public import Wormholes.PinPlusNaturality

/-!
# Faithfulness of the Pin⁺ stabilization

A product with an even number of factors acts by the original Clifford
inclusion. A product with an odd number changes sign on reversing the
three auxiliary axes. Neither can lie in the kernel except the identity.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus

open CliffordAlgebra

variable {V L : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]

local notation "C[" X "]" => CliffordAlgebra (form X)
local notation "StabilizedSpace" => Stabilized V L
local notation "i" => ι (form V)

local notation "D" => WithLp 2 (L × WithLp 2 (L × L))
local notation "c" => includeLeft V D
local notation "σ" => stabilizedClifford (LinearIsometryEquiv.refl ℝ V) (LinearIsometryEquiv.neg ℝ (E := L))
variable (unitVector : L) (hd : ‖unitVector‖ = 1)
local notation "φ" => stabilize V unitVector hd

theorem stabilize_parity {x : C[V]} (hx : x ∈ pinPlus V) :
    (φ x = c x ∧ σ (φ x) = φ x) ∨
    ((∀ v : V, φ (x * i v) = c (x * i v)) ∧ σ (φ x) = -φ x) := by
  unfold pinPlus at hx
  induction hx using Submonoid.closure_induction_right with
  | one => left; simp only [map_one, and_self]
  | mul_right x _ y hy ih =>
    rcases hy with ⟨n, _, rfl⟩
    have hflip : σ (φ (i n)) = -φ (i n) := by
      rw [stabilize_ι, rho_natural]
      exact rho_neg_det n unitVector
    rcases ih with ⟨he, hf⟩ | ⟨ho, hf⟩
    · right
      constructor
      · intro v
        rw [mul_assoc, map_mul, he, stabilize_pair, map_mul c, map_mul c, includeLeft_ι,
          includeLeft_ι]
      · rw [map_mul, map_mul, hf, hflip, mul_neg]
    · left
      exact ⟨ho n, by rw [map_mul, map_mul, hf, hflip, neg_mul_neg]⟩

theorem pinToSpin_injective : Function.Injective (pinToSpin V unitVector hd) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  have h : φ x.val = 1 := congrArg Subtype.val hx
  rcases stabilize_parity unitVector hd x.property with ⟨he, _⟩ | ⟨_, ho⟩
  · apply Subtype.ext
    apply includeLeft_injective V D
    change c x.val = c 1
    rw [← he, h, map_one]
  · rw [h, map_one] at ho
    have hn : (1 : ℝ) ≠ -1 := by norm_num
    have hne : (1 : C[StabilizedSpace]) ≠ -1 := by
      simpa only [map_one, map_neg] using (algebraMap ℝ C[StabilizedSpace]).injective.ne hn
    exact (hne ho).elim

end Wormholes.PinPlus
