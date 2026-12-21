module

public import Wormholes.PositiveKernel
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Conjugation of preparation kernels

Section 5.1 of arXiv:2607.01322v1 uses the conjugation of bordisms and the
reality of the partition function. At the level of kernels this gives an
equivalence of labels that conjugates overlaps. We extend that operation
to the separated completions and prove the inverse law on all vectors.
-/

@[expose] public noncomputable section

namespace Wormholes.PositiveKernel

variable {I J : Type*} (K : PositiveKernel I) (L : PositiveKernel J)
  (e : I ≃ J) (h : ∀ i j, L.value (e i) (e j) = star (K.value i j))

/-- Conjugate the coefficients of a superposition and relabel its preparations. -/
def conjugateSum : (I →₀ ℂ) →ₗ⋆[ℂ] L.Hilbert where
  toFun c := c.sum fun i a => star a • L.ket (e i)
  map_add' c d := by
    rw [Finsupp.sum_add_index'] <;> simp [add_smul]
  map_smul' r c := by
    rw [Finsupp.sum_smul_index] <;> simp [Finsupp.smul_sum, mul_smul]

include h in
theorem inner_conjugateSum (c d : I →₀ ℂ) :
    inner ℂ (L.conjugateSum e c) (L.conjugateSum e d) =
      star (inner ℂ (K.embed c) (K.embed d)) := by
  rw [K.inner_embed]
  change inner ℂ (c.sum fun i a => star a • L.ket (e i))
    (d.sum fun j b => star b • L.ket (e j)) = star (K.pairing c d)
  rw [Finsupp.sum_inner]
  simp only [Finsupp.inner_sum, inner_smul_left, inner_smul_right, L.inner_ket, h,
    pairing, Complex.star_def, map_finsuppSum, map_mul, mul_assoc, mul_left_comm]

include h in
theorem norm_conjugateSum (c : I →₀ ℂ) :
    ‖L.conjugateSum e c‖ = ‖K.embed c‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), K.inner_conjugateSum L e h,
    norm_eq_sqrt_re_inner (𝕜 := ℂ) (K.embed c)]
  simp

theorem embed_dense_for_conjugation : DenseRange K.embed := by
  change Dense (Set.range K.embed)
  rw [← LinearMap.coe_range, K.range_embed]
  exact K.dense_span_ket

/-- Completion of the conjugate-linear map on finite sums. -/
def conjugationIsometry (h : ∀ i j, L.value (e i) (e j) = star (K.value i j)) :
    K.Hilbert →ₗᵢ⋆[ℂ] L.Hilbert :=
  (L.conjugateSum e).extendOfIsometry (e := K.embed)
    K.embed_dense_for_conjugation
    (K.norm_conjugateSum L e h)

@[simp]
theorem conjugationIsometry_ket (i : I) :
    K.conjugationIsometry L e h (K.ket i) = L.ket (e i) := by
  have he : K.embed (Finsupp.single i 1) = K.ket i := by simp [K.embed_single]
  rw [← he, conjugationIsometry, LinearMap.extendOfIsometry_eq]
  simp [conjugateSum]

theorem conjugationIsometry_surjective :
    Function.Surjective (K.conjugationIsometry L e h) := by
  let f := K.conjugationIsometry L e h
  have hclosed : IsClosed (f.toLinearMap.range : Set L.Hilbert) :=
    f.isometry.isClosedEmbedding.isClosed_range
  have hspan : Submodule.span ℂ (Set.range L.ket) ≤ f.toLinearMap.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact ⟨K.ket (e.symm j), by simp [f]⟩
  have htop : (⊤ : Submodule ℂ L.Hilbert) ≤ f.toLinearMap.range := by
    simpa only [L.closure_span_ket] using
      (Submodule.span ℂ (Set.range L.ket)).topologicalClosure_minimal hspan hclosed
  intro y
  exact htop (Submodule.mem_top : y ∈ (⊤ : Submodule ℂ L.Hilbert))

/-- An overlap-conjugating equivalence of labels induces an antiunitary equivalence. -/
def conjugation (h : ∀ i j, L.value (e i) (e j) = star (K.value i j)) :
    K.Hilbert ≃ₗᵢ⋆[ℂ] L.Hilbert :=
  LinearIsometryEquiv.ofSurjective (K.conjugationIsometry L e h)
    (K.conjugationIsometry_surjective L e h)

@[simp]
theorem conjugation_ket (i : I) :
    K.conjugation L e h (K.ket i) = L.ket (e i) :=
  K.conjugationIsometry_ket L e h i

/-- The antiunitary acts on the quotient by the original coefficient formula. -/
theorem conjugation_embed (c : I →₀ ℂ) :
    K.conjugation L e h (K.embed c) = L.conjugateSum e c := by
  change K.conjugationIsometry L e h (K.embed c) = _
  rw [conjugationIsometry, LinearMap.extendOfIsometry_eq]

/-- Conjugation reverses all overlaps, including those of limit vectors. -/
theorem inner_conjugation (x y : K.Hilbert) :
    inner ℂ (K.conjugation L e h x) (K.conjugation L e h y) = star (inner ℂ x y) := by
  refine K.embed_dense_for_conjugation.induction_on₂
    (p := fun u v => inner ℂ (K.conjugation L e h u) (K.conjugation L e h v) =
      star (inner ℂ u v)) ?_ ?_ x y
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro c d
    rw [K.conjugation_embed L e h, K.conjugation_embed L e h]
    exact K.inner_conjugateSum L e h c d

/-- The action on the preparation vectors determines the antiunitary uniquely. -/
theorem conjugation_unique (U : K.Hilbert ≃ₗᵢ⋆[ℂ] L.Hilbert)
    (hU : ∀ i, U (K.ket i) = L.ket (e i)) :
    U = K.conjugation L e h := by
  have heq : U.toContinuousLinearEquiv.toContinuousLinearMap =
      (K.conjugation L e h).toContinuousLinearEquiv.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext_on K.dense_span_ket
    rintro _ ⟨i, rfl⟩
    exact (hU i).trans (K.conjugation_ket L e h i).symm
  ext x
  exact DFunLike.congr_fun heq x

include h in
theorem conjugation_reverse (i j : J) :
    K.value (e.symm i) (e.symm j) = star (L.value i j) := by
  simpa using (congrArg star (h (e.symm i) (e.symm j))).symm

/-- Reversing the label equivalence gives the inverse map on the entire completion. -/
theorem conjugation_symm :
    (K.conjugation L e h).symm = L.conjugation K e.symm (K.conjugation_reverse L e h) := by
  apply L.conjugation_unique
  intro j
  apply (K.conjugation L e h).injective
  simp

@[simp]
theorem conjugation_cancel (x : K.Hilbert) :
    L.conjugation K e.symm (K.conjugation_reverse L e h) (K.conjugation L e h x) = x := by
  rw [← K.conjugation_symm L e h, LinearIsometryEquiv.symm_apply_apply]

/-- An involutive reflection of a single label set gives an antiunitary involution. -/
theorem conjugation_involutive (r : I ≃ I)
    (hr : ∀ i j, K.value (r i) (r j) = star (K.value i j))
    (hr₂ : Function.Involutive r) :
    Function.Involutive (K.conjugation K r hr) := by
  have he : (K.conjugation K r hr).symm = K.conjugation K r hr := by
    apply K.conjugation_unique
    intro i
    rw [LinearIsometryEquiv.symm_apply_eq, K.conjugation_ket, hr₂ i]
  intro x
  exact (congrArg (fun U : K.Hilbert ≃ₗᵢ⋆[ℂ] K.Hilbert =>
    U (K.conjugation K r hr x)) he.symm).trans
    (LinearIsometryEquiv.symm_apply_apply _ _)

end Wormholes.PositiveKernel
