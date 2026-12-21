module

public import Wormholes.ExternalMove

/-!
# Applying a matrix map with trailing external factors

Swapping the product indices transports blockwise matrix movement
from leading external factors to trailing ones. The resulting map
acts on the first factor of elementary tensors and transports
arbitrary trailing probes.
-/

@[expose] public noncomputable section

open Matrix
open scoped Classical Kronecker

namespace Wormholes

variable {I J K L U V : Type*}

/-- Apply a linear matrix map independently at each pair of trailing labels. -/
def trailingMove (r : Matrix I J ℂ →ₗ[ℂ] Matrix K L ℂ) :
    Matrix (I × U) (J × V) ℂ →ₗ[ℂ] Matrix (K × U) (L × V) ℂ where
  toFun M := (externalMove r (M.submatrix Prod.swap Prod.swap)).submatrix Prod.swap Prod.swap
  map_add' M N := by
    funext x y
    exact congrFun (congrFun (r.map_add
      (fun i j => M (i, x.2) (j, y.2)) (fun i j => N (i, x.2) (j, y.2))) x.1) y.1
  map_smul' c M := by
    funext x y
    exact congrFun (congrFun (r.map_smul c (fun i j => M (i, x.2) (j, y.2))) x.1) y.1

@[simp]
theorem trailingMove_apply (r : Matrix I J ℂ →ₗ[ℂ] Matrix K L ℂ)
    (M : Matrix (I × U) (J × V) ℂ) (k : K) (u : U) (l : L) (v : V) :
    trailingMove r M (k, u) (l, v) = r (fun i j => M (i, u) (j, v)) k l := rfl

/-- Apply a probe transformation separately at each trailing label. -/
def suffixVectorMap (p : (K → ℂ) → (I → ℂ)) (a : K × U → ℂ) : I × U → ℂ :=
  (prefixVectorMap p (a ∘ Prod.swap)) ∘ Prod.swap

@[simp]
theorem suffixVectorMap_apply (p : (K → ℂ) → (I → ℂ))
    (a : K × U → ℂ) (i : I) (u : U) :
    suffixVectorMap p a (i, u) = p (fun k => a (k, u)) i := rfl

/-- Exchanging both product indices converts leading movement to trailing movement. -/
theorem trailingMove_submatrix (r : Matrix I J ℂ →ₗ[ℂ] Matrix K L ℂ)
    (M : Matrix (U × I) (V × J) ℂ) :
    trailingMove r (M.submatrix Prod.swap Prod.swap) =
      (externalMove r M).submatrix Prod.swap Prod.swap := rfl

/-- On an elementary tensor only the first factor is transformed. -/
theorem trailingMove_tensor (r : Matrix I J ℂ →ₗ[ℂ] Matrix K L ℂ)
    (M : Matrix I J ℂ) (u : Matrix U V ℂ) :
    trailingMove r (M ⊗ₖ u) = r M ⊗ₖ u := by
  funext x y
  change r (fun i j => M i j * u x.2 y.2) x.1 y.1 = r M x.1 y.1 * u x.2 y.2
  have hm : (fun i j => M i j * u x.2 y.2) = u x.2 y.2 • M := by
    funext i j
    exact mul_comm _ _
  rw [hm, map_smul]
  exact mul_comm _ _

private theorem swap_vector [Fintype I] [Fintype J] [Fintype U] [Fintype V]
    (M : Matrix (I × U) (J × V) ℂ) (a : I × U → ℂ) (b : J × V → ℂ) :
    star (a ∘ Prod.swap) ⬝ᵥ (M.submatrix Prod.swap Prod.swap).mulVec (b ∘ Prod.swap) =
      star a ⬝ᵥ M.mulVec b := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type,
    Matrix.submatrix_apply, Function.comp_apply, Prod.swap, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro u _
  exact Finset.sum_comm

/-- A matrix probe identity extends to arbitrary probes on trailing product factors. -/
theorem trailingMove_vector [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [Fintype U] [Fintype V]
    (r : Matrix I J ℂ →ₗ[ℂ] Matrix K L ℂ)
    (p : (K → ℂ) → (I → ℂ)) (q : (J → ℂ) → (L → ℂ))
    (h : ∀ (M : Matrix I J ℂ) (a : K → ℂ) (b : J → ℂ),
      star (p a) ⬝ᵥ M.mulVec b = star a ⬝ᵥ (r M).mulVec (q b))
    (M : Matrix (I × U) (J × V) ℂ) (a : K × U → ℂ) (b : J × V → ℂ) :
    star (suffixVectorMap p a) ⬝ᵥ M.mulVec b =
      star a ⬝ᵥ (trailingMove r M).mulVec (suffixVectorMap q b) := by
  have ht := externalMove_vector r p q h (M.submatrix Prod.swap Prod.swap)
    (a ∘ Prod.swap) (b ∘ Prod.swap)
  change star ((suffixVectorMap p a) ∘ Prod.swap) ⬝ᵥ
      (M.submatrix Prod.swap Prod.swap).mulVec (b ∘ Prod.swap) =
    star (a ∘ Prod.swap) ⬝ᵥ
      ((trailingMove r M).submatrix Prod.swap Prod.swap).mulVec
        ((suffixVectorMap q b) ∘ Prod.swap) at ht
  simpa only [swap_vector] using ht

end Wormholes
