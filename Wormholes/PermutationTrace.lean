module

public import Wormholes.DimensionIntegrality

/-!
# Signed permutation traces and falling products

The insertion decomposition of a permutation gives the falling-product
formula for a signed trace sum whenever adding a fixed point multiplies
the trace by `d`, and inserting into an existing cycle leaves it unchanged.
This is a numerical trace calculation; no categorical trace is assumed.
-/

@[expose] public noncomputable section

namespace Wormholes

/-- The sign of a finite permutation, valued in the real numbers. -/
def permSign {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℝ :=
  ((Equiv.Perm.sign σ : ℤ) : ℝ)

@[simp]
theorem permSign_one (n : ℕ) : permSign (1 : Equiv.Perm (Fin n)) = 1 := by
  simp [permSign]

theorem permSign_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permSign (σ * τ) = permSign σ * permSign τ := by
  simp only [permSign, Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul]

@[simp]
theorem permSign_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) : permSign σ⁻¹ = permSign σ := by
  simp only [permSign, Equiv.Perm.sign_inv]

@[simp]
theorem permSign_sq {n : ℕ} (σ : Equiv.Perm (Fin n)) : permSign σ ^ 2 = 1 := by
  calc
    permSign σ ^ 2 = permSign σ⁻¹ * permSign σ := by rw [permSign_inv, pow_two]
    _ = permSign (σ⁻¹ * σ) := (permSign_mul _ _).symm
    _ = 1 := by simp

/-- Inserting a new fixed point preserves the sign; inserting it into an
existing cycle reverses the sign. -/
theorem permSign_decomposeFin {n : ℕ} (p : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    permSign (Equiv.Perm.decomposeFin.symm (p, σ)) =
      (if p = 0 then 1 else -1) * permSign σ := by
  unfold permSign
  rw [Equiv.Perm.decomposeFin.symm_sign]
  split_ifs <;> simp

/-- A trace obeying the permutation insertion recurrence has signed sum
equal to the falling product of its one-strand dimension. -/
theorem signed_sum_trace (d : ℝ) (T : ∀ n : ℕ, Equiv.Perm (Fin n) → ℝ)
    (h₀ : T 0 1 = 1)
    (hstep : ∀ (n : ℕ) (p : Fin (n + 1)) (σ : Equiv.Perm (Fin n)),
      T (n + 1) (Equiv.Perm.decomposeFin.symm (p, σ)) =
        (if p = 0 then d else 1) * T n σ)
    (n : ℕ) : ∑ σ, permSign σ * T n σ = fallingProduct d n := by
  induction n with
  | zero =>
      rw [Fintype.sum_subsingleton _ (1 : Equiv.Perm (Fin 0))]
      simp [h₀, fallingProduct]
  | succ n ih =>
      calc
        (∑ σ, permSign σ * T (n + 1) σ) =
            ∑ p : Fin (n + 1), ∑ σ : Equiv.Perm (Fin n),
              permSign (Equiv.Perm.decomposeFin.symm (p, σ)) *
                T (n + 1) (Equiv.Perm.decomposeFin.symm (p, σ)) := by
          rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm
            (fun σ => permSign σ * T (n + 1) σ), Fintype.sum_prod_type]
        _ = ∑ p : Fin (n + 1),
            (if p = 0 then d else -1) * ∑ σ : Equiv.Perm (Fin n), permSign σ * T n σ := by
          apply Finset.sum_congr rfl
          intro p _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro σ _
          rw [hstep, permSign_decomposeFin]
          split_ifs <;> ring
        _ = (d - (n : ℝ)) * fallingProduct d n := by
          rw [ih, Fin.sum_univ_succ]
          simp
          ring
        _ = fallingProduct d (n + 1) := by
          simp only [fallingProduct, Finset.prod_range_succ]
          exact mul_comm _ _

end Wormholes
