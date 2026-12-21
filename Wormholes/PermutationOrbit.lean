module

public import Wormholes.AlternatingNorm
public import Wormholes.PermutationInsertion

/-!
# Integrality from permutation orbit vectors

A unitary permutation action and a distinguished vector in each degree
supply a trace and its orbit Gram form. The fixed-point and crossing
identities imply the permutation insertion recurrence. The alternating
norm argument then forces the parameter to be a nonnegative integer.

The action and the two gluing identities are hypotheses.
-/

@[expose] public noncomputable section

namespace Wormholes

/-- A unitary permutation action with the two required gluing identities. -/
structure PermutationOrbit (H : ℕ → Type*)
    [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℂ (H n)] (d : ℝ) where
  act : ∀ n : ℕ, Equiv.Perm (Fin n) → (H n ≃ₗᵢ[ℂ] H n)
  one : ∀ n x, act n 1 x = x
  mul : ∀ n σ τ x, act n (σ * τ) x = act n σ (act n τ x)
  vec : ∀ n, H n
  empty : ‖vec 0‖ = 1
  fixed : ∀ n σ,
    inner ℂ (vec (n + 1)) (act (n + 1) (permTail σ) (vec (n + 1))) =
      (d : ℂ) * inner ℂ (vec n) (act n σ (vec n))
  cross : ∀ n (τ σ : Equiv.Perm (Fin (n + 1))),
    inner ℂ (act (n + 2) (permTail τ) (vec (n + 2)))
      (act (n + 2) (Equiv.swap 0 1) (act (n + 2) (permTail σ) (vec (n + 2)))) =
        inner ℂ (act (n + 1) τ (vec (n + 1))) (act (n + 1) σ (vec (n + 1)))

namespace PermutationOrbit

variable {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)]
  [∀ n, InnerProductSpace ℂ (H n)] {d : ℝ} (O : PermutationOrbit H d)

/-- The real matrix coefficient at the distinguished vector. -/
def trace (n : ℕ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  (inner ℂ (O.vec n) (O.act n σ (O.vec n))).re

theorem inner_act_inv (n : ℕ) (σ : Equiv.Perm (Fin n)) (x y : H n) :
    inner ℂ x (O.act n σ⁻¹ y) = inner ℂ (O.act n σ x) y := by
  rw [← (O.act n σ).inner_map_map x (O.act n σ⁻¹ y), ← O.mul,
    mul_inv_cancel, O.one]

/-- The full complex Gram coefficient is determined by the relative permutation. -/
theorem gram_complex (n : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    inner ℂ (O.act n σ (O.vec n)) (O.act n τ (O.vec n)) =
      inner ℂ (O.vec n) (O.act n (σ⁻¹ * τ) (O.vec n)) := by
  have h := (O.act n σ⁻¹).inner_map_map (O.act n σ (O.vec n)) (O.act n τ (O.vec n))
  rw [← O.mul, inv_mul_cancel, O.one, ← O.mul] at h
  exact h.symm

/-- The real Gram law used by the alternating norm theorem. -/
theorem gram (n : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    (inner ℂ (O.act n σ (O.vec n)) (O.act n τ (O.vec n))).re = O.trace n (σ⁻¹ * τ) :=
  congrArg Complex.re (O.gram_complex n σ τ)

@[simp]
theorem trace_empty : O.trace 0 1 = 1 := by
  simp [trace, O.one, inner_self_eq_norm_sq_to_K, O.empty]

theorem trace_fixed (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    O.trace (n + 1) (permTail σ) = d * O.trace n σ := by
  have h := congrArg Complex.re (O.fixed n σ)
  simpa only [trace, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    using h

/-- Inserting the new strand into an existing cycle preserves the coefficient. -/
theorem insert_succ_complex (n : ℕ) (p : Fin (n + 1)) (σ : Equiv.Perm (Fin (n + 1))) :
    inner ℂ (O.vec (n + 2))
      (O.act (n + 2) (Equiv.Perm.decomposeFin.symm (p.succ, σ)) (O.vec (n + 2))) =
        inner ℂ (O.vec (n + 1)) (O.act (n + 1) σ (O.vec (n + 1))) := by
  let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 p
  rw [decomposeFin_insert, O.mul, O.mul, O.mul, O.inner_act_inv]
  rw [← O.mul (n + 2) (permTail τ) (permTail σ) (O.vec (n + 2)), ← permTail_mul,
    O.cross, O.gram_complex, inv_mul_cancel_left]

/-- The fixed-point and crossing identities give the exact real insertion
recurrence required for the signed permutation trace. -/
theorem insert (n : ℕ) (p : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    O.trace (n + 1) (Equiv.Perm.decomposeFin.symm (p, σ)) =
      (if p = 0 then d else 1) * O.trace n σ := by
  refine Fin.cases ?_ (fun p => ?_) p
  · change O.trace (n + 1) (permTail σ) = d * O.trace n σ
    exact O.trace_fixed n σ
  · cases n with
    | zero => exact Fin.elim0 p
    | succ n =>
      simpa only [Fin.succ_ne_zero, ite_false, one_mul, trace] using
        congrArg Complex.re (O.insert_succ_complex n p σ)

include O

/-- Positive permutation orbits force the parameter to be an integer. -/
theorem integral : ∃ m : ℕ, d = (m : ℝ) :=
  exists_nat_eq_of_permutation_gram d O.trace O.trace_empty O.insert
    (fun n σ => O.act n σ (O.vec n)) O.gram

end PermutationOrbit
end Wormholes
