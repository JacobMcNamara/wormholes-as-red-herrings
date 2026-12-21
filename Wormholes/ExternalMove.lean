module

public import Wormholes.TensorSlice

/-!
# Applying a linear matrix map to external blocks

A linear map of rectangular matrices acts independently on every pair of
external labels. This construction commutes with slicing and tensoring,
and lifts any compatible pair of probe transformations.
-/

@[expose] public noncomputable section
open Matrix
open scoped Classical Kronecker

namespace Wormholes

variable {I J K L U V : Type*}

/-- Apply a linear matrix map separately to each external block. -/
def externalMove (r : Matrix I J ℂ →ₗ[ℂ] Matrix K L ℂ) :
    Matrix (U × I) (V × J) ℂ →ₗ[ℂ] Matrix (U × K) (V × L) ℂ where
  toFun M x y := r (fun i j => M (x.1,i) (y.1,j)) x.2 y.2
  map_add' M N := by
    funext x y
    exact congrFun (congrFun (r.map_add
      (fun i j => M (x.1,i) (y.1,j)) (fun i j => N (x.1,i) (y.1,j))) x.2) y.2
  map_smul' c M := by
    funext x y
    exact congrFun (congrFun (r.map_smul c (fun i j => M (x.1,i) (y.1,j))) x.2) y.2

@[simp] theorem externalMove_apply (r : Matrix I J ℂ →ₗ[ℂ] Matrix K L ℂ)
    (M : Matrix (U × I) (V × J) ℂ) (u : U) (v : V) (k : K) (l : L) :
    externalMove r M (u,k) (v,l) = r (fun i j => M (u,i) (v,j)) k l := rfl

/-- Apply a probe transformation independently at each external label. -/
def prefixVectorMap (p : (K → ℂ) → (I → ℂ)) (a : U × K → ℂ) : U × I → ℂ :=
  fun z => p (fun k => a (z.1,k)) z.2

@[simp] theorem prefixVectorMap_apply (p : (K → ℂ) → (I → ℂ))
    (a : U × K → ℂ) (u : U) (i : I) :
    prefixVectorMap p a (u,i) = p (fun k => a (u,k)) i := rfl

private theorem slice_blocks [Fintype U] [Fintype V]
    (u : Matrix U V ℂ) (M : Matrix (U × I) (V × J) ℂ) :
    matrixSlice u M = ∑ a : U, ∑ b : V, star (u a b) •
      (fun i j => M (a,i) (b,j)) := by
  funext i j
  simp only [matrixSlice_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Slicing the external factors commutes with a linear map on each block. -/
theorem matrixSlice_externalMove [Fintype U] [Fintype V]
    (r : Matrix I J ℂ →ₗ[ℂ] Matrix K L ℂ) (u : Matrix U V ℂ)
    (M : Matrix (U × I) (V × J) ℂ) :
    matrixSlice u (externalMove r M) = r (matrixSlice u M) := by
  calc
    matrixSlice u (externalMove r M) =
        ∑ a : U, ∑ b : V, star (u a b) • r (fun i j => M (a,i) (b,j)) :=
      slice_blocks u (externalMove r M)
    _ = r (∑ a : U, ∑ b : V, star (u a b) •
        (fun i j => M (a,i) (b,j))) := by
      symm
      exact (map_sum r _ _).trans (Finset.sum_congr rfl (fun a _ =>
        (map_sum r (fun b : V => star (u a b) •
          ((fun i j => M (a,i) (b,j)) : Matrix I J ℂ)) Finset.univ).trans
          (Finset.sum_congr rfl (fun b _ =>
            r.map_smul (star (u a b)) (fun i j => M (a,i) (b,j))))))
    _ = r (matrixSlice u M) := congrArg r (slice_blocks u M).symm

/-- On an elementary tensor only the second factor is transformed. -/
theorem externalMove_tensor (r : Matrix I J ℂ →ₗ[ℂ] Matrix K L ℂ)
    (u : Matrix U V ℂ) (M : Matrix I J ℂ) :
    externalMove r (u ⊗ₖ M) = u ⊗ₖ r M := by
  funext x y
  change r (u x.1 y.1 • M) x.2 y.2 = u x.1 y.1 * r M x.2 y.2
  rw [map_smul]
  rfl

private theorem external_block_vector [Fintype U] [Fintype V] [Fintype I] [Fintype J]
    (M : Matrix (U × I) (V × J) ℂ) (a : U × I → ℂ) (b : V × J → ℂ) :
    star a ⬝ᵥ M.mulVec b =
      ∑ u : U, ∑ v : V, star (fun i => a (u,i)) ⬝ᵥ
        Matrix.mulVec (fun i j => M (u,i) (v,j)) (fun j => b (v,j)) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Finset.sum_comm]

/-- A probe identity on individual matrices extends to arbitrary external
probes, without a product-factorization assumption. -/
theorem externalMove_vector [Fintype U] [Fintype V]
    [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    (r : Matrix I J ℂ →ₗ[ℂ] Matrix K L ℂ)
    (p : (K → ℂ) → (I → ℂ)) (q : (J → ℂ) → (L → ℂ))
    (h : ∀ (M : Matrix I J ℂ) (a : K → ℂ) (b : J → ℂ),
      star (p a) ⬝ᵥ M.mulVec b = star a ⬝ᵥ (r M).mulVec (q b))
    (M : Matrix (U × I) (V × J) ℂ) (a : U × K → ℂ) (b : V × J → ℂ) :
    star (prefixVectorMap p a) ⬝ᵥ M.mulVec b =
      star a ⬝ᵥ (externalMove r M).mulVec (prefixVectorMap q b) := by
  rw [external_block_vector M (prefixVectorMap p a) b,
    external_block_vector (externalMove r M) a (prefixVectorMap q b)]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  exact h (fun i j => M (u,i) (v,j)) (fun k => a (u,k)) (fun j => b (v,j))

end Wormholes
