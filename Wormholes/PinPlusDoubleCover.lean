module

public import Wormholes.PinPlusKernel
public import Wormholes.PinPlusFaithful

/-!
# The two lifts above each orthogonal transformation

A nonzero real space has a unit vector. Its two opposite lifts have
product minus one, giving both central scalars inside the generated
group. The stabilized map preserves this central sign.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus

open CliffordAlgebra

variable {V L : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]

local notation "C[" X "]" => CliffordAlgebra (form X)

variable [FiniteDimensional ℝ V]

variable [Nontrivial V]

omit [FiniteDimensional ℝ V] in
theorem neg_one_mem_pinPlus : (-1 : C[V]) ∈ pinPlus V := by
  obtain ⟨n, hn⟩ := exists_norm_eq V (show (0 : ℝ) ≤ 1 by norm_num)
  have h := (pinPlus V).mul_mem
    (unit_mem_pinPlus (n := -n) (by rwa [norm_neg])) (unit_mem_pinPlus hn)
  rwa [map_neg, neg_mul, vector_sq (x := n) (by simp [hn])] at h

def pinDeck (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Nontrivial V] :
    pinPlus V := ⟨-1, neg_one_mem_pinPlus⟩

omit [FiniteDimensional ℝ V] in
theorem pinDeck_val : (pinDeck V).val = -1 := rfl

omit [FiniteDimensional ℝ V] in
theorem pinDeck_ne_one : pinDeck V ≠ 1 := by
  intro h
  have e : (-1 : C[V]) = 1 := congrArg Subtype.val h
  have he : (-1 : ℝ) ≠ 1 := by norm_num
  exact he ((algebraMap ℝ C[V]).injective (by rw [map_neg, map_one, e]))

omit [FiniteDimensional ℝ V] in
theorem pinDeck_mul (x : pinPlus V) : (pinDeck V * x).val = -x.val :=
  neg_one_mul x.val

omit [FiniteDimensional ℝ V] in
theorem pinDeck_central (x : pinPlus V) : pinDeck V * x = x * pinDeck V :=
  Subtype.ext ((pinDeck_mul x).trans (mul_neg_one x.val).symm)

omit [FiniteDimensional ℝ V] in
theorem pinDeck_square : pinDeck V * pinDeck V = 1 := by
  apply Subtype.ext
  rw [pinDeck_mul, pinDeck_val, neg_neg]
  rfl

omit [FiniteDimensional ℝ V] in
theorem pinToSpin_deck (unitVector : L) (hd : ‖unitVector‖ = 1) :
    (pinToSpin V unitVector hd (pinDeck V)).val = -1 := by
  rw [pinToSpin_val, pinDeck_val, map_neg, map_one]

theorem pinProjection_deck : pinProjection V (pinDeck V) = 1 :=
  (pinProjection_kernel _).mpr (Or.inr rfl)

theorem pinProjection_two (f : V ≃ₗᵢ[ℝ] V) :
    ∃ x : pinPlus V, pinDeck V * x ≠ x ∧
      ∀ y : pinPlus V, pinProjection V y = f ↔ y = x ∨ y = pinDeck V * x := by
  obtain ⟨x, rfl⟩ := pinProjection_surjective f
  refine ⟨x, fun he => pinDeck_ne_one (mul_right_cancel (he.trans (one_mul x).symm)), ?_⟩
  intro y
  rw [pinProjection_fiber, ← pinDeck_mul, Subtype.val_inj, Subtype.val_inj]

end Wormholes.PinPlus
