module

public import Wormholes.BUWeightedNormSq
public import Wormholes.BUPositivity

/-!
# The trace of a positive endomorphism in 𝒞_BU

Sum the diagonal coefficients in a decomposition into simple objects,
weighting each copy of μ by d_μ. For a morphism f, the sum for f† ∘ f
is the squared Hilbert–Schmidt norm of f, possibly infinite. It is
independent of the decomposition.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped ENNReal

namespace Wormholes.TracePairingData.CBU

universe w
variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}
  {partitionFunction : PartitionFunction reflection} {traceFolds : bordisms.TraceFolds}
  {μ X Y : CBU.{w} bordisms partitionFunction traceFolds} (cylinders : bordisms.CylinderSemigroup)
    (d : SectorResolution X)

/-- The coefficient of a square on a sector vector is its squared image norm. -/
theorem sectorCoeff_square (h : IsSector μ) (a : μ ⟶ X) (f : X ⟶ Y) :
    sectorCoeff h a a (f ≫ dagger f) = ((‖a ≫ f‖ ^ 2 : ℝ) : ℂ) := by
  rw [sectorCoeff_apply, ← sectorGram_self h (a ≫ f)]
  apply smul_left_injective ℂ h.1
  dsimp only
  rw [← sectorGram_spec, ← sectorGram_spec, dagger_comp]
  simp only [Category.assoc]

namespace SectorResolution

/-- The weighted diagonal sum, evaluated on positive endomorphisms. -/
def diagonalTrace (f : X ⟶ X) : ℝ≥0∞ :=
  ∑' i : d.occurrences, d.sectorDimension cylinders i *
    ENNReal.ofReal (sectorCoeff (d.sector cylinders i) i.val.inclusion i.val.inclusion f).re

theorem diagonalTrace_square (f : X ⟶ Y) :
    d.diagonalTrace cylinders (f ≫ dagger f) = d.weightedNormSq cylinders f := by
  unfold diagonalTrace weightedNormSq
  apply tsum_congr
  intro i
  rw [sectorCoeff_square, Complex.ofReal_re, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem weightedNormSq_eq_zero_iff (f : X ⟶ Y) : d.weightedNormSq cylinders f = 0 ↔ f = 0 := by
  unfold weightedNormSq
  rw [tsum_eq_zero_iff]
  constructor
  · intro h
    apply d.hom_ext
    intro i
    have hw : d.sectorDimension cylinders i ≠ 0 := (zero_lt_one.trans_le (d.one_le_sectorDimension cylinders
      i)).ne'
    have hi := h i
    rw [mul_eq_zero_iff_left hw, sq_eq_zero_iff, eNorm_eq_zero] at hi
    simpa only [Limits.comp_zero] using hi
  · rintro rfl i
    simp

end SectorResolution

/-- The extended trace on positive endomorphisms. For general endomorphisms
`ofReal` discards negative coefficients, so no trace property is asserted there. -/
def positiveTrace (f : X ⟶ X) : ℝ≥0∞ :=
  (Classical.choice (atomic cylinders X)).diagonalTrace cylinders f

/-- Any resolution computes the trace of a square. -/
theorem positiveTrace_square (f : X ⟶ Y) :
    positiveTrace cylinders (f ≫ dagger f) = d.weightedNormSq cylinders f := by
  unfold positiveTrace
  rw [SectorResolution.diagonalTrace_square, SectorResolution.weightedNormSq_independent cylinders _ d]

theorem positiveTrace_cyclic (f : X ⟶ Y) :
    positiveTrace cylinders (f ≫ dagger f) = positiveTrace cylinders (dagger f ≫ f) := by
  obtain ⟨e⟩ := atomic cylinders X
  obtain ⟨e'⟩ := atomic cylinders Y
  have ht := positiveTrace_square cylinders e' (dagger f)
  rw [dagger_dagger] at ht
  rw [positiveTrace_square cylinders e, ht, e.weightedNormSq_dagger cylinders e']

theorem positiveTrace_square_eq_zero_iff (f : X ⟶ Y) :
    positiveTrace cylinders (f ≫ dagger f) = 0 ↔ f = 0 := by
  obtain ⟨e⟩ := atomic cylinders X
  rw [positiveTrace_square cylinders e, e.weightedNormSq_eq_zero_iff]

open scoped EndOrder

theorem sectorCoeff_re_nonneg (h : IsSector μ) (a : μ ⟶ X) {f : X ⟶ X}
    (hf : 0 ≤ End.of f) : 0 ≤ (sectorCoeff h a a f).re := by
  obtain ⟨b,rfl⟩ := exists_square_of_nonneg hf
  rw [sectorCoeff_square, Complex.ofReal_re]
  exact sq_nonneg _

theorem positiveTrace_eq_diagonalTrace {f : X ⟶ X} (hf : 0 ≤ End.of f) :
    positiveTrace cylinders f = d.diagonalTrace cylinders f := by
  obtain ⟨b,rfl⟩ := exists_square_of_nonneg hf
  rw [positiveTrace_square cylinders d, d.diagonalTrace_square]

theorem positiveTrace_add {f g : X ⟶ X} (hf : 0 ≤ End.of f) (hg : 0 ≤ End.of g) :
    positiveTrace cylinders (f + g) = positiveTrace cylinders f + positiveTrace cylinders g := by
  unfold positiveTrace SectorResolution.diagonalTrace
  rw [← tsum_add]
  apply tsum_congr
  intro i
  rw [map_add, Complex.add_re,
    ENNReal.ofReal_add (sectorCoeff_re_nonneg _ _ hf) (sectorCoeff_re_nonneg _ _ hg), mul_add]

theorem positiveTrace_eq_zero_iff {f : X ⟶ X} (hf : 0 ≤ End.of f) :
    positiveTrace cylinders f = 0 ↔ f = 0 := by
  obtain ⟨b,rfl⟩ := exists_square_of_nonneg hf
  rw [positiveTrace_square_eq_zero_iff]
  constructor
  · rintro rfl
    simp
  · intro hb
    have hn := cstar_identity b
    rw [hb, norm_zero, eq_comm, sq_eq_zero_iff, norm_eq_zero] at hn
    exact hn

end Wormholes.TracePairingData.CBU
