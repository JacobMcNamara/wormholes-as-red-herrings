module

public import Mathlib

/-!
# An operator represented by a ket is compact

An evolution operator whose matrix coefficients are represented by a vector in
the Hilbert tensor product is compact. We state the result through pure vectors
and their inner products, so it also applies to any concrete completed tensor
product model with the stated density property. No state space is assumed finite
dimensional. The proof approximates the representing ket by finite-rank kets.
-/

@[expose] public noncomputable section

namespace Wormholes

open InnerProductSpace

variable {H Hbar L E : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [NormedAddCommGroup Hbar] [InnerProductSpace ℂ Hbar]
variable [NormedAddCommGroup L] [InnerProductSpace ℂ L]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Inner-product factorization gives the usual product norm on pure vectors. -/
theorem norm_tensorPure (τ : L → Hbar → E)
    (hinner : ∀ u v y z, inner ℂ (τ u v) (τ y z) = inner ℂ u y * inner ℂ v z)
    (u : L) (v : Hbar) : ‖τ u v‖ = ‖u‖ * ‖v‖ := by
  have hsq : ‖τ u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
    have h := hinner u v u v
    simp only [inner_self_eq_norm_sq_to_K] at h
    exact_mod_cast h
  nlinarith [norm_nonneg (τ u v), mul_nonneg (norm_nonneg u) (norm_nonneg v)]

/-- The operator norm of a difference is bounded by the norm of the difference
of the corresponding kets. -/
theorem opNorm_sub_le_tensorKet_sub (τ : L → Hbar → E)
    (hinner : ∀ u v y z, inner ℂ (τ u v) (τ y z) = inner ℂ u y * inner ℂ v z)
    (J : H ≃ₗᵢ⋆[ℂ] Hbar) (T S : H →L[ℂ] L) (k l : E)
    (hT : ∀ x y, inner ℂ y (T x) = inner ℂ (τ y (J x)) k)
    (hS : ∀ x y, inner ℂ y (S x) = inner ℂ (τ y (J x)) l) :
    ‖T - S‖ ≤ ‖k - l‖ := by
  apply ContinuousLinearMap.opNorm_le_of_re_inner_le (norm_nonneg _)
  intro x y hx hy
  have hcoeff : inner ℂ y ((T - S) x) = inner ℂ (τ y (J x)) (k - l) := by
    simp [hT, hS]
  calc
    (inner ℂ ((T - S) x) y).re = (inner ℂ y ((T - S) x)).re :=
      inner_re_symm (𝕜 := ℂ) _ _
    _ ≤ ‖inner ℂ y ((T - S) x)‖ := Complex.re_le_norm _
    _ = ‖inner ℂ (τ y (J x)) (k - l)‖ := congrArg norm hcoeff
    _ ≤ ‖τ y (J x)‖ * ‖k - l‖ := norm_inner_le_norm _ _
    _ = ‖k - l‖ := by rw [norm_tensorPure τ hinner, J.norm_map, hx, hy]; simp

variable [CompleteSpace L]

/-- Representing the matrix coefficients by a ket makes the
represented operator compact. The codomain is complete; no finite-dimensional
or compactness assumption on the operator is used. -/
theorem isCompactOperator_of_tensorKet (τ : L → Hbar → E)
    (hinner : ∀ u v y z, inner ℂ (τ u v) (τ y z) = inner ℂ u y * inner ℂ v z)
    (hdense : (Submodule.span ℂ {τ u v | (u : L) (v : Hbar)}).topologicalClosure = ⊤)
    (J : H ≃ₗᵢ⋆[ℂ] Hbar) (T : H →L[ℂ] L) (k : E)
    (hcoeff : ∀ x y, inner ℂ y (T x) = inner ℂ (τ y (J x)) k) :
    IsCompactOperator T := by
  have hfinite (l : E) (hl : l ∈ Submodule.span ℂ {τ u v | (u : L) (v : Hbar)}) :
      ∃ S : H →L[ℂ] L, IsCompactOperator S ∧
        ∀ x y, inner ℂ y (S x) = inner ℂ (τ y (J x)) l := by
    induction hl using Submodule.span_induction with
    | mem l hl =>
      obtain ⟨u, v, rfl⟩ := hl
      let φ : H →L[ℂ] ℂ :=
        (innerSLFlip ℂ v).comp J.toContinuousLinearEquiv.toContinuousLinearMap
      let S : H →L[ℂ] L := φ.smulRight u
      refine ⟨S, ?_, ?_⟩
      · change IsCompactOperator ((ContinuousLinearMap.toSpanSingleton ℂ u) ∘ φ)
        exact (isCompactOperator_of_locallyCompactSpace_dom φ).clm_comp
          (ContinuousLinearMap.toSpanSingleton ℂ u)
      · intro x y
        change inner ℂ y (inner ℂ (J x) v • u) = inner ℂ (τ y (J x)) (τ u v)
        rw [inner_smul_right, hinner]
        ring
    | zero =>
      refine ⟨0, isCompactOperator_zero, ?_⟩
      intro x y
      simp
    | add l m hl hm ihl ihm =>
      obtain ⟨S, hSc, hS⟩ := ihl
      obtain ⟨R, hRc, hR⟩ := ihm
      refine ⟨S + R, hSc.add hRc, ?_⟩
      intro x y
      simp [hS, hR]
    | smul a l hl ih =>
      obtain ⟨S, hSc, hS⟩ := ih
      refine ⟨a • S, hSc.smul a, ?_⟩
      intro x y
      simp [hS]
  have hclosed : IsClosed {S : H →L[ℂ] L | IsCompactOperator S} :=
    isClosed_setOfPred_isCompactOperator
  change T ∈ {S : H →L[ℂ] L | IsCompactOperator S}
  rw [← hclosed.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hspanDense : Dense (Submodule.span ℂ {τ u v | (u : L) (v : Hbar)} : Set E) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr hdense
  obtain ⟨l, hl, hkl⟩ := hspanDense.exists_dist_lt k hε
  obtain ⟨S, hSc, hS⟩ := hfinite l hl
  refine ⟨S, hSc, ?_⟩
  rw [dist_eq_norm] at hkl ⊢
  exact (opNorm_sub_le_tensorKet_sub τ hinner J T S k l hcoeff hS).trans_lt hkl

end Wormholes
