module

public import Wormholes.BUSector

/-!
# Hilbert spaces of multiplicities of simple sectors

For a simple sector μ the coefficient of the scalar endomorphism
`g ≫ dagger f` is the inner product of f and g in Hom(μ, X).
Its norm is the already complete uniform operator norm of that hom space.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {μ X : CBU.{w} bordisms partitionFunction traceFolds}

/-- The identity of a nonzero simple object has norm one. -/
theorem IsSector.id_norm (h : IsSector μ) : ‖𝟙 μ‖ = 1 := by
  have hi := cstar_identity (𝟙 μ)
  rw [dagger_id, Category.id_comp] at hi
  have hp : 0 < ‖𝟙 μ‖ := norm_pos_iff.mpr h.1
  nlinarith

/-- The scalar of the dagger product, conjugate-linear in the first variable. -/
def sectorGram (h : IsSector μ) (f g : μ ⟶ X) : ℂ :=
  (h.2 (g ≫ dagger f)).choose

theorem sectorGram_spec (h : IsSector μ) (f g : μ ⟶ X) :
    g ≫ dagger f = sectorGram h f g • 𝟙 μ :=
  (h.2 (g ≫ dagger f)).choose_spec

/-- Normalizing a nonzero arrow to an isometry computes the scalar of its
positive dagger product, including the sign of that scalar. -/
theorem sectorGram_self (h : IsSector μ) (f : μ ⟶ X) :
    sectorGram h f f = ((‖f‖ ^ 2 : ℝ) : ℂ) := by
  apply smul_left_injective ℂ h.1
  change sectorGram h f f • 𝟙 μ = ((‖f‖ ^ 2 : ℝ) : ℂ) • 𝟙 μ
  rw [← sectorGram_spec]
  by_cases hf : f = 0
  · subst f
    simp
  obtain ⟨c, hc, hd⟩ := h.normalize hf
  have hn := cstar_identity (c • f)
  rw [hd, h.id_norm, norm_smul, mul_pow] at hn
  have hm : c * star c * ((‖f‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_mul, ← hn, Complex.ofReal_one]
  rw [dagger_smul, Linear.smul_comp, Linear.comp_smul, smul_smul] at hd
  apply smul_right_injective (μ ⟶ μ) (mul_ne_zero hc (star_ne_zero.mpr hc))
  change (c * star c) • (f ≫ dagger f) =
    (c * star c) • (((‖f‖ ^ 2 : ℝ) : ℂ) • 𝟙 μ)
  rw [hd, smul_smul, hm, one_smul]

/-- The multiplicity Hilbert structure on the actual hom space. Its norm and
uniformity are the existing ones, so completeness is inherited unchanged. -/
@[instance_reducible] def sectorInner (h : IsSector μ) (X : CBU.{w} bordisms partitionFunction traceFolds) : InnerProductSpace ℂ (μ ⟶ X) where
  toNormedSpace := homNormedSpace μ X
  inner := sectorGram h
  norm_sq_eq_re_inner f := by
    change ‖f‖ ^ 2 = (sectorGram h f f).re
    rw [sectorGram_self, Complex.ofReal_re]
  conj_inner_symm f g := by
    change star (sectorGram h g f) = sectorGram h f g
    apply smul_left_injective ℂ h.1
    have hc := congrArg dagger (sectorGram_spec h g f)
    rw [dagger_comp, dagger_dagger, dagger_smul, dagger_id] at hc
    exact hc.symm.trans (sectorGram_spec h f g)
  add_left f g k := by
    apply smul_left_injective ℂ h.1
    change sectorGram h (f + g) k • 𝟙 μ = (sectorGram h f k + sectorGram h g k) • 𝟙 μ
    rw [add_smul, ← sectorGram_spec, ← sectorGram_spec, ← sectorGram_spec,
      dagger_add, Preadditive.comp_add]
  smul_left f g c := by
    apply smul_left_injective ℂ h.1
    change sectorGram h (c • f) g • 𝟙 μ = (star c * sectorGram h f g) • 𝟙 μ
    rw [mul_smul, ← sectorGram_spec, ← sectorGram_spec, dagger_smul, Linear.comp_smul]

/-- The inner product recovers the morphism-level dagger pairing. -/
theorem sectorInner_spec (h : IsSector μ) (f g : μ ⟶ X) :
    letI := sectorInner h X
    g ≫ dagger f = inner ℂ f g • 𝟙 μ :=
  sectorGram_spec h f g

end Wormholes.TracePairingData.CBU
