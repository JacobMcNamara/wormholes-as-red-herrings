module

public import Wormholes.PinPlusSupport
public import Wormholes.PinPlusOrthogonal
public import Wormholes.PinPlusHyperplane

/-!
# The kernel of Pin⁺(V) → O(V)

The homomorphism sends a unit vector to reflection in its orthogonal
hyperplane. It is surjective. Its kernel consists of ±1. To prove
this, first show that an element of the twisted center of the Clifford
algebra is scalar, then compute its square for a product of unit vectors.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus

open CliffordAlgebra

variable {V L : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L]

local notation "C[" X "]" => CliffordAlgebra (form X)
local notation "i" => ι (form V)

variable [FiniteDimensional ℝ V]

namespace Support

theorem scalar_of_move (x : C[V]) (h : ∀ v : V, involute x * i v = i v * x)
    (s : Submodule ℝ V) (hx : x ∈ generated s) : ∃ r : ℝ, algebraMap ℝ C[V] r = x := by
  generalize hk : Module.finrank ℝ s = k
  induction k using Nat.strong_induction_on generalizing s with
  | ind k ih =>
    by_cases hs : s = ⊥
    · subst s
      apply Algebra.mem_bot.mp
      refine (show generated (⊥ : Submodule ℝ V) ≤ ⊥ from Algebra.adjoin_le ?_) hx
      rintro _ ⟨v, hv, rfl⟩
      have hv0 : v = 0 := by simpa using hv
      rw [hv0, map_zero]
      exact zero_mem _
    · have : Nontrivial s := Submodule.nontrivial_iff_ne_bot.mpr hs
      obtain ⟨u, hu⟩ := exists_norm_eq s (show (0 : ℝ) ≤ 1 by norm_num)
      have hn : inner ℝ (u : V) u = 1 := by
        rw [real_inner_self_eq_norm_sq, show ‖(u : V)‖ = 1 from hu, one_pow]
      have hlt : perpendicular s (u : V) < s := by
        refine lt_of_le_not_ge inf_le_left ?_
        intro he
        have hz : inner ℝ (u : V) u = 0 := (he u.property).2
        exact one_ne_zero (hn.symm.trans hz)
      subst k
      exact ih _ (Submodule.finrank_lt_finrank_of_lt hlt) _
        (remove_axis hn u.property hx (h u)) rfl

theorem twisted_center (x : C[V]) (h : ∀ v : V, involute x * i v = i v * x) :
    ∃ r : ℝ, algebraMap ℝ C[V] r = x := by
  apply scalar_of_move x h ⊤
  rw [generated, Submodule.top_coe, Set.image_univ, adjoin_range_ι]
  exact Algebra.mem_top

end Support

theorem pinProjection_surjective : Function.Surjective (pinProjection V) :=
  surjective_of_reflections (pinProjection V) (fun n hn =>
    ⟨reflectionLift n hn, pinProjection_reflection n hn⟩)

theorem pinProjection_kernel (x : pinPlus V) :
    pinProjection V x = 1 ↔ x.val = 1 ∨ x.val = -1 := by
  constructor
  · intro hp
    have h (v : V) : involute x.val * i v = i v * x.val := by
      have ha := pinProjection_action x v
      rw [hp] at ha
      change _ = i v at ha
      have he := congrArg (fun z => z * x.val) ha
      simpa only [mul_assoc _ (reverse x.val), (pinPlus_reverse x.property).2, mul_one] using he
    obtain ⟨r, hr⟩ := Support.twisted_center x.val h
    have he : r * r = 1 := by
      apply (algebraMap ℝ C[V]).injective
      have ha := (pinPlus_reverse x.property).2
      rw [← hr, reverse.commutes] at ha
      rwa [map_mul, map_one]
    rw [← hr]
    rcases mul_self_eq_one_iff.mp he with h1 | h1
    · exact Or.inl (by rw [h1, map_one])
    · exact Or.inr (by rw [h1, map_neg, map_one])
  · intro ho
    apply LinearIsometryEquiv.ext
    intro v
    apply vector_injective
    rw [← pinProjection_action]
    change _ = i v
    rcases ho with ho | ho <;> rw [ho] <;> simp

theorem pinProjection_fiber (x y : pinPlus V) :
    pinProjection V x = pinProjection V y ↔ x.val = y.val ∨ x.val = -y.val := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, pinProjection_kernel]
  have h : (x * y⁻¹).val * y.val = x.val :=
    congrArg Subtype.val (inv_mul_cancel_right x y)
  constructor
  · rintro (he | he)
    · left; rw [he, one_mul] at h; exact h.symm
    · right; rw [he, neg_one_mul] at h; exact h.symm
  · have hi : y.val * (y⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel y)
    change _ → x.val * (y⁻¹).val = 1 ∨ x.val * (y⁻¹).val = -1
    rintro (he | he)
    · left; rw [he, hi]
    · right; rw [he, neg_mul, hi]

end Wormholes.PinPlus
