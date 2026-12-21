module

public import HilbertKernel.PositiveKernel
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Topology.Algebra.Module.Basic

/-!
# Continuity and separability of a kernel realization

Limits of the real diagonal and mixed overlaps imply norm convergence
of the kernel vectors. Joint continuity of the kernel on a separable
space of labels then yields separability of the completed Hilbert space.
-/

@[expose] public noncomputable section

open Filter Topology TopologicalSpace

namespace Wormholes.PositiveKernel

variable {I : Type*} (K : Wormholes.PositiveKernel I)

/-- The squared distance between preparation states depends on only three overlaps. -/
theorem norm_ket_sub_sq (i j : I) :
    ‖K.ket i - K.ket j‖ ^ 2 =
      (K.value i i).re - 2 * (K.value i j).re + (K.value j j).re := by
  rw [norm_sub_sq (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ) (K.ket i),
    norm_sq_eq_re_inner (𝕜 := ℂ) (K.ket j)]
  simp only [K.inner_ket, RCLike.re_eq_complex_re]

/-- A formula for the distance that also applies to degenerate kernels. -/
theorem norm_ket_sub (i j : I) :
    ‖K.ket i - K.ket j‖ =
      Real.sqrt ((K.value i i).re - 2 * (K.value i j).re + (K.value j j).re) := by
  rw [← K.norm_ket_sub_sq, Real.sqrt_sq (norm_nonneg _)]

/-- Convergence of the real diagonal and mixed overlaps suffices for norm convergence.
This formulation works for arbitrary filters, hence also for nets and one-sided limits. -/
theorem tendsto_ket_of_re_overlap_tendsto {A : Type*} {l : Filter A}
    {f : A → I} {i : I}
    (hdiag : Tendsto (fun a => (K.value (f a) (f a)).re) l (𝓝 (K.value i i).re))
    (hmixed : Tendsto (fun a => (K.value (f a) i).re) l (𝓝 (K.value i i).re)) :
    Tendsto (fun a => K.ket (f a)) l (𝓝 (K.ket i)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hsq : Tendsto
      (fun a => (K.value (f a) (f a)).re - 2 * (K.value (f a) i).re +
        (K.value i i).re) l (𝓝 0) := by
    convert (hdiag.sub (tendsto_const_nhds.mul hmixed)).add tendsto_const_nhds using 1
    congr 1
    ring
  simpa only [K.norm_ket_sub, Real.sqrt_zero] using hsq.sqrt

/-- Scalar diagonal and mixed overlap limits imply convergence of preparation states. -/
theorem tendsto_ket_of_overlap_tendsto {A : Type*} {l : Filter A}
    {f : A → I} {i : I}
    (hdiag : Tendsto (fun a => K.value (f a) (f a)) l (𝓝 (K.value i i)))
    (hmixed : Tendsto (fun a => K.value (f a) i) l (𝓝 (K.value i i))) :
    Tendsto (fun a => K.ket (f a)) l (𝓝 (K.ket i)) := by
  apply K.tendsto_ket_of_re_overlap_tendsto
  · exact Complex.continuous_re.continuousAt.tendsto.comp hdiag
  · exact Complex.continuous_re.continuousAt.tendsto.comp hmixed

/-- In particular, a cylinder acting on a label converges to that preparation at zero
whenever its diagonal and mixed overlaps have the required positive-time limits. -/
theorem tendsto_ket_cylinder_zero {cylinder : ℝ → I} {i : I}
    (hdiag : Tendsto (fun β => K.value (cylinder β) (cylinder β))
      (𝓝[>] (0 : ℝ)) (𝓝 (K.value i i)))
    (hmixed : Tendsto (fun β => K.value (cylinder β) i)
      (𝓝[>] (0 : ℝ)) (𝓝 (K.value i i))) :
    Tendsto (fun β => K.ket (cylinder β)) (𝓝[>] (0 : ℝ)) (𝓝 (K.ket i)) :=
  K.tendsto_ket_of_overlap_tendsto hdiag hmixed

section TopologicalLabels

variable [TopologicalSpace I]

/-- Joint continuity of the scalar overlap kernel implies norm continuity of preparations. -/
theorem continuous_ket
    (hK : Continuous (fun p : I × I => K.value p.1 p.2)) : Continuous K.ket := by
  apply continuous_iff_continuousAt.mpr
  intro i
  apply K.tendsto_ket_of_overlap_tendsto
  · exact (hK.comp (continuous_id.prodMk continuous_id)).tendsto i
  · exact (hK.comp (continuous_id.prodMk continuous_const)).tendsto i

/-- The kernel is continuous exactly when its canonical preparation map is continuous. -/
theorem continuous_value_iff_continuous_ket :
    Continuous (fun p : I × I => K.value p.1 p.2) ↔ Continuous K.ket := by
  constructor
  · exact K.continuous_ket
  · intro hket
    simpa only [Function.comp_def, K.inner_ket] using
      (hket.comp continuous_fst).inner (𝕜 := ℂ) (hket.comp continuous_snd)

/-- A continuous family of vectors indexed by a separable space generates a
separable completed Hilbert space. -/
theorem separableSpace_of_continuous_ket [SeparableSpace I]
    (hket : Continuous K.ket) : SeparableSpace K.Hilbert := by
  apply K.dense_span_ket.isSeparable_iff.mp
  exact (TopologicalSpace.isSeparable_range hket).span

/-- Separability of source labels and continuity of overlaps imply separability of the
completed Hilbert space. -/
theorem separableSpace_of_continuous_value [SeparableSpace I]
    (hK : Continuous (fun p : I × I => K.value p.1 p.2)) : SeparableSpace K.Hilbert :=
  K.separableSpace_of_continuous_ket (K.continuous_ket hK)

end TopologicalLabels

end Wormholes.PositiveKernel

namespace HilbertKernel.PositiveKernel

export Wormholes.PositiveKernel (norm_ket_sub_sq norm_ket_sub tendsto_ket_of_re_overlap_tendsto
  tendsto_ket_of_overlap_tendsto tendsto_ket_cylinder_zero continuous_ket
  continuous_value_iff_continuous_ket separableSpace_of_continuous_ket
  separableSpace_of_continuous_value)

end HilbertKernel.PositiveKernel
