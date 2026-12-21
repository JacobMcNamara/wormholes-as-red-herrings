module

public import HilbertSum.Diagonal
public import HilbertSum.OperatorFunctionals

/-!
# Coefficient tests through a specified dual realization

Use the given identification with a dual Banach space to express a
weak-star point as an arrow. The same identification is used on
individual blocks and on the entire Hilbert sum.
-/

@[expose] public noncomputable section

namespace HilbertSum

variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  (e : B ≃ₗᵢ[ℂ] StrongDual ℂ E) (u : WeakDual ℂ E → B)
  (hu : ∀ φ, e.symm (WeakDual.toStrongDual φ) = u φ)

include hu in
theorem continuous_sum_through_dual {I : Type*} {X Y : I → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, InnerProductSpace ℂ (X i)]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, InnerProductSpace ℂ (Y i)]
    (L : ∀ i, B →L[ℂ] (X i →L[ℂ] Y i))
    (hb : ∀ i b, ‖L i b‖ ≤ ‖b‖)
    (hc : ∀ i (x : X i) (y : Y i), Continuous fun φ => inner ℂ y (L i (u φ) x))
    (A : B → (lp X 2 →L[ℂ] lp Y 2))
    (ha : ∀ b x i, A b x i = L i b (x i))
    (x : lp X 2) (y : lp Y 2) :
    Continuous fun φ => inner ℂ y (A (u φ) x) := by
  let T := fun i => (L i).comp e.symm.toLinearIsometry.toContinuousLinearMap
  have hT : ∀ i φ, ‖T i φ‖ ≤ ‖φ‖ :=
    fun i φ => (hb i (e.symm φ)).trans_eq (e.symm.norm_map φ)
  have he : ∀ i φ, T i (WeakDual.toStrongDual φ) = L i (u φ) :=
    fun i φ => congrArg (L i) (hu φ)
  apply (continuous_diagonal_coeff T hT
    (fun i a b => (hc i a b).congr fun φ => by rw [he]) x y).congr
  intro φ
  rw [lp.inner_eq_tsum]
  exact tsum_congr fun i => by rw [ha, he]

include hu in
theorem continuous_operator_through_dual {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    (L : B →ₗᵢ[ℂ] (X →L[ℂ] Y)) (A : B → (X →L[ℂ] Y)) (ha : ∀ b, L b = A b)
    (hc : ∀ x y, Continuous fun φ => inner ℂ y (A (u φ) x))
    (ψ : operatorFunctionals X Y) :
    Continuous fun φ => ψ.val (A (u φ)) := by
  let T := L.toContinuousLinearMap.comp e.symm.toLinearIsometry.toContinuousLinearMap
  have he : ∀ φ, T (WeakDual.toStrongDual φ) = A (u φ) :=
    fun φ => (congrArg L (hu φ)).trans (ha _)
  apply (continuous_ultraweak_of_coeff T
    (fun x y => (hc x y).congr fun φ => by rw [he]) ψ).congr
  intro φ
  rw [he]

end HilbertSum
