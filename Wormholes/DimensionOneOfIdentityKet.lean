module

public import Mathlib

/-!
# A unit tensor ket representing the identity determines a line

The tensor coefficient identity and a unit norm force the identity ket
to be a pure tensor. Its matrix coefficients then show that the original
state space is spanned by one unit vector.
-/

@[expose] public noncomputable section

namespace Wormholes

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

/-- A norm-one ket with the tensor matrix coefficients of the identity
forces the state space to be a single complex line. -/
theorem exists_unit_vector_of_identity_ket
    (p : E →L[ℂ] F →L[ℂ] G)
    (hp : ∀ x y z w, inner ℂ (p x z) (p y w) = inner ℂ x y * inner ℂ z w)
    (hdense : (Submodule.span ℂ {p x y | (x : E) (y : F)}).topologicalClosure = ⊤)
    (J : E ≃ₗᵢ⋆[ℂ] F) (z : G) (hz : ‖z‖ = 1)
    (hcoeff : ∀ x y : E, inner ℂ (p y (J x)) z = inner ℂ y x) :
    ∃ x : E, ‖x‖ = 1 ∧ (∀ y : E, ∃ c : ℂ, y = c • x) ∧ p x (J x) = z := by
  have hnonzero : ∃ v : E, v ≠ 0 := by
    by_contra! hzero
    have hspan : Submodule.span ℂ {p x y | (x : E) (y : F)} ≤ ⊥ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x, y, rfl⟩
      change p x y = 0
      simp only [hzero x, map_zero, zero_apply]
    have hbot : (⊤ : Submodule ℂ G) ≤ ⊥ := by
      rw [← hdense]
      exact Submodule.topologicalClosure_minimal _ hspan
        (by change IsClosed ({0} : Set G); exact isClosed_singleton)
    have hz0 : z = 0 := hbot (Submodule.mem_top : z ∈ (⊤ : Submodule ℂ G))
    have : (0 : ℝ) = 1 := by simpa only [hz0, norm_zero] using hz
    norm_num at this
  obtain ⟨v, hv⟩ := hnonzero
  let x : E := (‖v‖⁻¹ : ℂ) • v
  have hx : ‖x‖ = 1 := norm_smul_inv_norm hv
  have hpx : ‖p x (J x)‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : 0 ≤ (1 : ℝ))).mp
    have h := congrArg norm (hp x x (J x) (J x))
    simpa only [inner_self_eq_norm_sq_to_K, norm_mul, norm_pow, RCLike.norm_ofReal,
      Real.norm_eq_abs, abs_norm, J.norm_map, hx, abs_one, one_pow, mul_one] using h
  have heq : p x (J x) = z :=
    (inner_eq_one_iff_of_norm_eq_one hpx hz).mp
      ((hcoeff x x).trans (inner_self_eq_one_of_norm_eq_one hx))
  refine ⟨x, hx, ?_, heq⟩
  intro y
  refine ⟨inner ℂ (J y) (J x), ?_⟩
  apply ext_inner_left ℂ
  intro w
  rw [inner_smul_right]
  calc
    inner ℂ w y = inner ℂ (p w (J y)) z := (hcoeff y w).symm
    _ = inner ℂ w x * inner ℂ (J y) (J x) := by rw [← heq, hp]
    _ = inner ℂ (J y) (J x) * inner ℂ w x := mul_comm _ _

end Wormholes
