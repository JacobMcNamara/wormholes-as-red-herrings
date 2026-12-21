module

public import Mathlib

/-!
# Positivity on finite real combinations

The Gram matrix of any finite family of formal combinations is a
compression of the kernel matrix on the union of their supports.
-/

@[expose] public noncomputable section

open Matrix

namespace Wormholes

variable {X : Type*}

/-- Extend a real kernel linearly in both arguments. -/
def formGram (k : X → X → ℝ) : (X →₀ ℝ) →ₗ[ℝ] (X →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ (fun i => Finsupp.linearCombination ℝ (k i))

@[simp] theorem formGram_single_single (k : X → X → ℝ) (x y : X) (a b : ℝ) :
    formGram k (Finsupp.single x a) (Finsupp.single y b) = a * b * k x y := by
  simp [formGram, mul_assoc]

private theorem combination_on_support {M : Type*} [AddCommMonoid M] [Module ℝ M]
    {s : Finset X} {x : X →₀ ℝ} (hx : x ∈ Finsupp.supported ℝ ℝ (s : Set X))
    (v : X → M) :
    Finsupp.linearCombination ℝ v x = ∑ i : s, x i.val • v i.val :=
  (Finsupp.linearCombination_apply_of_mem_supported ℝ hx).trans
    (Finset.sum_coe_sort s (fun i => x i • v i)).symm

theorem formGram_positive (k : X → X → ℝ)
    (hk : ∀ s : Finset X, (Matrix.of (fun i j : ↥s => k i.val j.val)).PosSemidef)
    {J : Type*} [Fintype J] (x : J → X →₀ ℝ) :
    (Matrix.of (fun a b => formGram k (x a) (x b))).PosSemidef := by
  classical
  let s := Finset.univ.biUnion (fun j => (x j).support)
  have hx (a : J) : x a ∈ Finsupp.supported ℝ ℝ (s : Set X) := by
    intro i hi
    exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hi⟩
  let P : Matrix ↥s J ℝ := Matrix.of fun i a => x a i.val
  have he : Matrix.of (fun a b => formGram k (x a) (x b)) =
      Pᴴ * Matrix.of (fun i j : ↥s => k i.val j.val) * P := by
    ext a b
    rw [Matrix.mul_assoc]
    simp only [Matrix.of_apply, formGram, combination_on_support (hx a),
      LinearMap.sum_apply, LinearMap.smul_apply, combination_on_support (hx b),
      smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply, P, star_trivial]
    simp only [mul_comm (k _ _)]
  rw [he]
  exact (hk s).conjTranspose_mul_mul_same P

end Wormholes
