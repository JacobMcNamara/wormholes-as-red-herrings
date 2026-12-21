module

public import Wormholes.TFDOrthogonal
public import Wormholes.TFDPairing
public import Wormholes.TFDUnique

/-!
# The thermofield double as a norm-convergent Hilbert sum

For any orthonormal Hilbert basis the kernel of the operator has the
same vector expansion. The diagonal specialization is the thermofield
double of Section 5. Convergence follows from the vector representing
the matrix coefficients, even when the index set is infinite.
-/

@[expose] public noncomputable section

namespace Wormholes.HilbertPair

variable {E K L ι : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L]
  (p : HilbertPair E K L) (J : E ≃ₗᵢ⋆[ℂ] K) (T : E →L[ℂ] E)
  (e : HilbertBasis ι ℂ E)

theorem tfd_orthogonal (i j : ι) (h : i ≠ j) :
    inner ℂ (p.pure (T (e i)) (J (e i))) (p.pure (T (e j)) (J (e j))) = 0 := by
  rw [p.pure_inner, antiunitary_inner_map, e.orthonormal.inner_eq_zero h.symm, mul_zero]

theorem tfd_term_inner (i : ι) :
    inner ℂ (p.pure (T (e i)) (J (e i))) (p.pure (T (e i)) (J (e i))) =
      inner ℂ (T (e i)) (T (e i)) := by
  rw [p.pure_inner, antiunitary_inner_map, inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (e i),
    e.orthonormal.norm_eq_one]
  simp

variable [CompleteSpace L] (z : L) (h :
  ∀ x y, inner ℂ (p.pure y (J x)) z = inner ℂ y (T x))

include h

theorem tfd_hasSum : HasSum (fun i => p.pure (T (e i)) (J (e i))) z := by
  have s := summable_of_orthogonal_components _ z (p.tfd_orthogonal J T e)
    (fun i => (h (e i) (T (e i))).trans (p.tfd_term_inner J T e i).symm)
  have he : ∑' i, p.pure (T (e i)) (J (e i)) = z := by
    apply p.tfd_ext J
    intro x y
    exact ((s.hasSum.mapL (innerSL ℂ (p.pure y (J x)))).unique
      (p.tfd_pairing J T e x y)).trans (h x y).symm
  exact he ▸ s.hasSum

theorem tfd_norm_sq :
    HasSum (fun i => ‖T (e i)‖ ^ 2) (‖z‖ ^ 2) := by
  refine (hasSum_norm_sq_of_orthogonal _ z (p.tfd_orthogonal J T e)
    (p.tfd_hasSum J T e z h)).congr_fun ?_
  intro i
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← p.tfd_term_inner J T e i, inner_self_eq_norm_sq]

theorem tfd_diagonal (r : ι → ℂ) (hr : ∀ i, T (e i) = r i • e i) :
    HasSum (fun i => r i • p.pure (e i) (J (e i))) z := by
  refine (p.tfd_hasSum J T e z h).congr_fun ?_
  intro i
  rw [hr, map_smul]
  rfl

end Wormholes.HilbertPair
