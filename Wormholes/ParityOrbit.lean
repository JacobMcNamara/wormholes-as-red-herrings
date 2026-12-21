module

public import Wormholes.PermutationOrbit

/-!
# Removing a parity sign from permutation orbit identities

An involutive crossing scalar is either one or minus one. In the latter
case, twisting the unitary permutation action by its sign character
converts the crossing identity to the ordinary permutation orbit identity.
The distinguished vectors and the dimension parameter are unchanged.
-/

@[expose] public noncomputable section

namespace Wormholes.PermutationOrbit

/-- Twist a unitary by the real sign of a permutation. -/
def signTwist {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n : ℕ} (σ : Equiv.Perm (Fin n)) (u : E ≃ₗᵢ[ℂ] E) : E ≃ₗᵢ[ℂ] E :=
  if permSign σ = 1 then u else u.trans (LinearIsometryEquiv.neg ℂ)

@[simp]
theorem signTwist_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n : ℕ} (σ : Equiv.Perm (Fin n)) (u : E ≃ₗᵢ[ℂ] E) (x : E) :
    signTwist σ u x = (permSign σ : ℂ) • u x := by
  rcases sq_eq_one_iff.mp (permSign_sq σ) with h | h <;> norm_num [signTwist, h]

/-- An involutive parity factor in the crossing law can be removed by
twisting the action by the permutation sign when that factor is minus one. -/
def ofParity (H : ℕ → Type*) [∀ n, NormedAddCommGroup (H n)]
    [∀ n, InnerProductSpace ℂ (H n)] (d : ℝ) (e : ℂ) (he : e ^ 2 = 1)
    (act : ∀ n : ℕ, Equiv.Perm (Fin n) → (H n ≃ₗᵢ[ℂ] H n))
    (one : ∀ n x, act n 1 x = x)
    (mul : ∀ n σ τ x, act n (σ * τ) x = act n σ (act n τ x))
    (vec : ∀ n, H n) (empty : ‖vec 0‖ = 1)
    (fixed : ∀ n σ,
      inner ℂ (vec (n + 1)) (act (n + 1) (permTail σ) (vec (n + 1))) =
        (d : ℂ) * inner ℂ (vec n) (act n σ (vec n)))
    (cross : ∀ n (τ σ : Equiv.Perm (Fin (n + 1))),
      inner ℂ (act (n + 2) (permTail τ) (vec (n + 2)))
        (act (n + 2) (Equiv.swap 0 1) (act (n + 2) (permTail σ) (vec (n + 2)))) =
          e * inner ℂ (act (n + 1) τ (vec (n + 1))) (act (n + 1) σ (vec (n + 1)))) :
    PermutationOrbit H d := by
  classical
  by_cases h : e = 1
  · exact
      { act := act
        one := one
        mul := mul
        vec := vec
        empty := empty
        fixed := fixed
        cross := fun n τ σ => by simpa only [h, one_mul] using cross n τ σ }
  · have he' : e = -1 := (sq_eq_one_iff.mp he).resolve_left h
    refine
      { act := fun n σ => signTwist σ (act n σ)
        one := ?_
        mul := ?_
        vec := vec
        empty := empty
        fixed := ?_
        cross := ?_ }
    · intro n x
      simp only [signTwist_apply, permSign_one, Complex.ofReal_one, one_smul, one]
    · intro n σ τ x
      simp only [signTwist_apply, permSign_mul, Complex.ofReal_mul, map_smul,
        smul_smul, mul]
      rw [mul_comm]
    · intro n σ
      simp only [signTwist_apply, inner_smul_right, permSign_tail, fixed]
      ring
    · intro n τ σ
      have hswap : permSign (Equiv.swap (0 : Fin (n + 2)) 1) = -1 := by
        simpa only [Fin.succ_zero_eq_one] using permSign_swap_first (0 : Fin (n + 1))
      simp only [signTwist_apply, permSign_tail, hswap, map_smul,
        inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      rw [cross, he']
      push_cast
      ring

end Wormholes.PermutationOrbit
