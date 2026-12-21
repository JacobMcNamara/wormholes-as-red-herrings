module
public import Wormholes.PermutationOrbit

/-!
# Complex permutation coefficients from the insertion recurrence

The initial value and insertion recurrence determine every coefficient,
without taking real parts or assuming a closed formula for cycle counts.
-/
public section
namespace Wormholes

/-- Uniqueness of a complex-valued permutation recurrence. -/
theorem permutation_recurrence_unique (d : ℂ)
    (T S : ∀ n : ℕ, Equiv.Perm (Fin n) → ℂ)
    (h₀ : T 0 1 = S 0 1)
    (hT : ∀ n p σ, T (n+1) (Equiv.Perm.decomposeFin.symm (p,σ)) =
      (if p = 0 then d else 1) * T n σ)
    (hS : ∀ n p σ, S (n+1) (Equiv.Perm.decomposeFin.symm (p,σ)) =
      (if p = 0 then d else 1) * S n σ) :
    ∀ n σ, T n σ = S n σ := by
  intro n
  induction n with
  | zero =>
    intro σ
    have hσ : σ = 1 := Subsingleton.elim _ _
    simpa only [hσ] using h₀
  | succ n ih =>
    intro σ
    obtain ⟨⟨p,τ⟩,rfl⟩ := Equiv.Perm.decomposeFin.symm.surjective σ
    rw [hT, hS, ih]

namespace PermutationOrbit
variable {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)]
  [∀ n, InnerProductSpace ℂ (H n)] {d : ℝ} (O : PermutationOrbit H d)

/-- The empty complex coefficient is normalized to one. -/
theorem complex_empty : inner ℂ (O.vec 0) (O.act 0 1 (O.vec 0)) = 1 := by
  simp only [O.one, inner_self_eq_norm_sq_to_K, O.empty]
  norm_num

/-- The full complex insertion recurrence. -/
theorem insert_complex (n : ℕ) (p : Fin (n+1)) (σ : Equiv.Perm (Fin n)) :
    inner ℂ (O.vec (n+1))
      (O.act (n+1) (Equiv.Perm.decomposeFin.symm (p,σ)) (O.vec (n+1))) =
      (if p = 0 then (d : ℂ) else 1) * inner ℂ (O.vec n) (O.act n σ (O.vec n)) := by
  refine Fin.cases ?_ (fun p => ?_) p
  · change inner ℂ (O.vec (n+1)) (O.act (n+1) (permTail σ) (O.vec (n+1))) = _
    simpa only [ite_true] using O.fixed n σ
  · cases n with
    | zero => exact Fin.elim0 p
    | succ n =>
      simpa only [Fin.succ_ne_zero, ite_false, one_mul] using O.insert_succ_complex n p σ

/-- Any complex trace with the same initial value and insertion rule agrees
with the entire orbit coefficient, not only its real part. -/
theorem trace_eq_of_recurrence
    (T : ∀ n : ℕ, Equiv.Perm (Fin n) → ℂ) (h₀ : T 0 1 = 1)
    (hT : ∀ n p σ, T (n+1) (Equiv.Perm.decomposeFin.symm (p,σ)) =
      (if p = 0 then (d : ℂ) else 1) * T n σ) (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    T n σ = inner ℂ (O.vec n) (O.act n σ (O.vec n)) :=
  permutation_recurrence_unique (d : ℂ) T
    (fun n σ => inner ℂ (O.vec n) (O.act n σ (O.vec n)))
    (h₀.trans O.complex_empty.symm) hT O.insert_complex n σ

end PermutationOrbit
end Wormholes
