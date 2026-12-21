module

public import Wormholes.TensorSlice
public import Wormholes.MixedPowerTranspose

/-!
# Oriented word moves with external tensor factors

The word move acts separately on every pair of external labels. It commutes
with contraction of those labels and transports arbitrary probes, which
need not factor as products of external and word probes.
-/

@[expose] public noncomputable section
open Matrix
open scoped Classical Kronecker

namespace Wormholes

/-- Apply the oriented word move while preserving the external labels. -/
def tensorMove (e : ℂ) (d a b n m : ℕ) {U V : Type*}
    (M : Matrix (U × PowerBasisIndex d (n+1) × PowerBasisIndex d a)
      (V × PowerBasisIndex d m × PowerBasisIndex d b) ℂ) :
    Matrix (U × PowerBasisIndex d n × PowerBasisIndex d a)
      (V × PowerBasisIndex d m × PowerBasisIndex d (b+1)) ℂ :=
  fun x y => mixedPowerTranspose e d a b n m
    (fun z w => M (x.1,z) (y.1,w)) x.2 y.2

/-- The first probe, with its external label kept fixed. -/
def tensorInsertVector (e : ℂ) (d a n : ℕ) {U : Type*} (w : Fin d → ℂ)
    (p : U × PowerBasisIndex d n × PowerBasisIndex d a → ℂ) :
    U × PowerBasisIndex d (n+1) × PowerBasisIndex d a → ℂ :=
  fun z => mixedInsertVector e d a n w (fun t => p (z.1,t)) z.2

/-- The second probe, with its external label kept fixed. -/
def tensorInsertDualVector (e : ℂ) (d b m : ℕ) {V : Type*} (w : Fin d → ℂ)
    (s : V × PowerBasisIndex d m × PowerBasisIndex d b → ℂ) :
    V × PowerBasisIndex d m × PowerBasisIndex d (b+1) → ℂ :=
  fun z => mixedInsertDualVector e d b m w (fun t => s (z.1,t)) z.2

@[simp] theorem tensorMove_apply (e : ℂ) (d a b n m : ℕ) {U V : Type*}
    (M : Matrix (U × PowerBasisIndex d (n+1) × PowerBasisIndex d a)
      (V × PowerBasisIndex d m × PowerBasisIndex d b) ℂ)
    (u : U) (v : V) (x : PowerBasisIndex d n) (q : PowerBasisIndex d a)
    (y : PowerBasisIndex d m) (i : Fin d) (r : PowerBasisIndex d b) :
    tensorMove e d a b n m M (u,x,q) (v,y,Fin.cons i r) =
      e ^ (a+b) * M (u,Fin.cons i x,q) (v,y,r) := by
  exact mixedPowerTranspose_apply e d a b n m (fun z w => M (u,z) (v,w)) x q y i r

/-- Slicing the external factors commutes with the oriented word move. -/
theorem matrixSlice_tensorMove (e : ℂ) (d a b n m : ℕ) {U V : Type*}
    [Fintype U] [Fintype V] (u : Matrix U V ℂ)
    (M : Matrix (U × PowerBasisIndex d (n+1) × PowerBasisIndex d a)
      (V × PowerBasisIndex d m × PowerBasisIndex d b) ℂ) :
    matrixSlice u (tensorMove e d a b n m M) =
      mixedPowerTranspose e d a b n m (matrixSlice u M) := by
  funext x y
  simp only [matrixSlice_apply, tensorMove, mixedPowerTranspose]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  apply Finset.sum_congr rfl
  intro w hw
  ring

/-- On a pure tensor the move acts on the word matrix alone. -/
theorem tensorMove_tensor (e : ℂ) (d a b n m : ℕ) {U V : Type*}
    (u : Matrix U V ℂ)
    (M : Matrix (PowerBasisIndex d (n+1) × PowerBasisIndex d a) (PowerBasisIndex d m × PowerBasisIndex d b) ℂ) :
    tensorMove e d a b n m (u ⊗ₖ M) = u ⊗ₖ mixedPowerTranspose e d a b n m M := by
  funext x y
  change e ^ (a+b) * (u x.1 y.1 *
      M (Fin.cons (y.2.2 0) x.2.1,x.2.2) (y.2.1,Fin.tail y.2.2)) =
    u x.1 y.1 * (e ^ (a+b) *
      M (Fin.cons (y.2.2 0) x.2.1,x.2.2) (y.2.1,Fin.tail y.2.2))
  ring

private theorem block_vector {U V I J : Type*}
    [Fintype U] [Fintype V] [Fintype I] [Fintype J]
    (M : Matrix (U × J) (V × I) ℂ) (p : U × J → ℂ) (s : V × I → ℂ) :
    star p ⬝ᵥ M.mulVec s =
      ∑ u : U, ∑ v : V, star (fun j => p (u,j)) ⬝ᵥ
        Matrix.mulVec (fun j i => M (u,j) (v,i)) (fun i => s (v,i)) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Finset.sum_comm]

/-- Probe transport holds for arbitrary external probes, including probes
that do not factor as tensor products. -/
theorem tensorMove_vector (e : ℂ) (he : e^2 = 1) (d a b n m : ℕ)
    {U V : Type*} [Fintype U] [Fintype V]
    (M : Matrix (U × PowerBasisIndex d (n+1) × PowerBasisIndex d a)
      (V × PowerBasisIndex d m × PowerBasisIndex d b) ℂ)
    (p : U × PowerBasisIndex d n × PowerBasisIndex d a → ℂ)
    (s : V × PowerBasisIndex d m × PowerBasisIndex d b → ℂ) (w : Fin d → ℂ) :
    star (tensorInsertVector e d a n w p) ⬝ᵥ M.mulVec s =
      star p ⬝ᵥ (tensorMove e d a b n m M).mulVec (tensorInsertDualVector e d b m w s) := by
  rw [block_vector M (tensorInsertVector e d a n w p) s,
    block_vector (tensorMove e d a b n m M) p (tensorInsertDualVector e d b m w s)]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  exact mixedPowerTranspose_vector e he d a b n m (fun z t => M (u,z) (v,t))
    (fun z => p (u,z)) (fun t => s (v,t)) w

end Wormholes
