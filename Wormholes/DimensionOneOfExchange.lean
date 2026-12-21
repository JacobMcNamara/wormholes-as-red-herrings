module

public import Mathlib

/-!
# A criterion for a Hilbert space to have dimension one

Write p and q as tensor products. Suppose z has norm one and the
unitary T satisfies ⟨z ⊗ x, T(z ⊗ y)⟩ = ⟨x, y⟩. Then T fixes z ⊗ x.
An exchange formula for T on a single pair a, b with ⟨a ⊗ b, z⟩ ≠ 0
will suffice to show that the first Hilbert space is one-dimensional.
-/

@[expose] public noncomputable section

namespace Wormholes

variable {E F G H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The conclusion uses the inner products of pure tensors.
Surjectivity of the maps from tensor products is unnecessary. -/
theorem exists_unit_spanning_of_exchange
    (p : E →L[ℂ] F →L[ℂ] G)
    (hp : ∀ x y z w, inner ℂ (p x z) (p y w) = inner ℂ x y * inner ℂ z w)
    (q : G →L[ℂ] E →L[ℂ] H)
    (hq : ∀ x y z w, inner ℂ (q x z) (q y w) = inner ℂ x y * inner ℂ z w)
    (T : H ≃ₗᵢ[ℂ] H) (z : G) (hz : ‖z‖ = 1)
    (hcontraction : ∀ x y : E, inner ℂ (q z x) (T (q z y)) = inner ℂ x y)
    (a : E) (b c : F) (hab : inner ℂ (p a b) z ≠ 0)
    (hexchange : ∀ y : E, T (q (p a b) y) = q (p y c) a) :
    ∃ x : E, ‖x‖ = 1 ∧ ∀ y : E, ∃ r : ℂ, y = r • x := by
  have hfix (x : E) : T (q z x) = q z x := by
    have hi : inner ℂ (q z x) (T (q z x)) = inner ℂ (q z x) (q z x) := by
      rw [hcontraction, hq, inner_self_eq_one_of_norm_eq_one hz, one_mul]
    symm
    apply eq_of_norm_le_re_inner_eq_norm_sq (𝕜 := ℂ)
    · rw [T.norm_map]
    · rw [T.norm_map, hi, ← norm_sq_eq_re_inner]
  have hcoeff (y x : E) :
      inner ℂ (p a b) z * inner ℂ y x = inner ℂ (p y c) z * inner ℂ a x := by
    calc
      inner ℂ (p a b) z * inner ℂ y x =
          inner ℂ (q (p a b) y) (q z x) := (hq _ _ _ _).symm
      _ = inner ℂ (T (q (p a b) y)) (T (q z x)) := (T.inner_map_map _ _).symm
      _ = inner ℂ (q (p y c) a) (q z x) := by rw [hexchange, hfix]
      _ = inner ℂ (p y c) z * inner ℂ a x := hq _ _ _ _
  have hzero (x : E) (hx : inner ℂ a x = 0) : x = 0 := by
    have hi : inner ℂ (p a b) z * inner ℂ x x = 0 := by
      simpa only [hx, mul_zero] using hcoeff x x
    exact inner_self_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left hab)
  have ha : a ≠ 0 := by
    intro ha
    have hi : inner ℂ (p a b) (p a b) = 0 := by
      rw [hp, ha, inner_zero_left, zero_mul]
    exact hab (by rw [inner_self_eq_zero.mp hi, inner_zero_left])
  have haa : inner ℂ a a ≠ 0 := inner_self_ne_zero.mpr ha
  have hspan (y : E) : y = (inner ℂ a y / inner ℂ a a) • a := by
    apply sub_eq_zero.mp
    apply hzero
    rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ haa, sub_self]
  let x : E := (‖a‖⁻¹ : ℂ) • a
  refine ⟨x, norm_smul_inv_norm ha, ?_⟩
  intro y
  refine ⟨(inner ℂ a y / inner ℂ a a) * (‖a‖ : ℂ), ?_⟩
  have hn : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha)
  calc
    y = (inner ℂ a y / inner ℂ a a) • a := hspan y
    _ = ((inner ℂ a y / inner ℂ a a) * (‖a‖ : ℂ)) • x := by
      simp only [x, smul_smul, mul_assoc, mul_inv_cancel₀ hn, mul_one]

/-- On a space spanned by one vector, a twist with unit-vector overlap
`-1` on its dense tensor extension acts as negation on the spanning vector. -/
theorem twist_eq_neg_of_spanning
    (p : E →L[ℂ] F →L[ℂ] G)
    (hdense : (Submodule.span ℂ {p a b | (a : E) (b : F)}).topologicalClosure = ⊤)
    (T : E ≃ₗᵢ[ℂ] E) (V : G ≃ₗᵢ[ℂ] G)
    (hV : ∀ a b, V (p a b) = p (T a) b)
    (z : G) (hz : ‖z‖ = 1) (hzV : inner ℂ z (V z) = -1)
    (x : E) (hspan : ∀ y : E, ∃ c : ℂ, y = c • x) : T x = -x := by
  obtain ⟨c, hc⟩ := hspan (T x)
  have hT (y : E) : T y = c • y := by
    obtain ⟨d, rfl⟩ := hspan y
    rw [map_smul, hc, smul_comm]
  have heq : V.toContinuousLinearEquiv.toContinuousLinearMap =
      c • ContinuousLinearMap.id ℂ G := by
    apply ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr hdense)
    rintro _ ⟨a, b, rfl⟩
    change V (p a b) = c • p a b
    rw [hV, hT, map_smul, smul_apply]
  have hvz : V z = c • z := DFunLike.congr_fun heq z
  rw [hvz, inner_smul_right, inner_self_eq_one_of_norm_eq_one hz, mul_one] at hzV
  rw [hc, hzV, neg_one_smul]

end Wormholes
