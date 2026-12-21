module

public import WStar.Duality
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Testing a map through a Hilbert space

A weak-star to weak continuous map into a Hilbert space, followed
by any bounded linear map into a dual, is weak-star continuous.
The coefficient test uses the Riesz representation theorem.
-/

@[expose] public noncomputable section

open InnerProductSpace

namespace WStar.Duality

variable {A B H : Type*} [AddCommGroup A] [Module ℂ A] [Norm A]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (a : WStar.Duality A) (b : WStar.Duality B)

theorem normal_of_inner (g : A → H) (f : H →L[ℂ] B)
    (h : ∀ y, Continuous fun φ => inner ℂ y (g (a.weak.symm φ))) :
    a.Normal b (fun x => f (g x)) := by
  apply WeakDual.continuous_of_continuous_eval
  intro z
  let ψ : StrongDual ℂ H :=
    (WeakBilin.eval (topDualPairing ℂ b.pre) z).comp
      (⟨b.weak.toLinearMap, b.continuous_weak⟩ : B →L[ℂ] WeakDual ℂ b.pre) |>.comp f
  have he := h ((toDual ℂ H).symm ψ)
  simp only [toDual_symm_apply] at he
  exact he

end WStar.Duality
