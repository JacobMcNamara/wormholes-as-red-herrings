module

public import SuperHilbert.CoefficientSystem
public import SuperHilbert.UnitaryAverage
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# A coefficient criterion for generating all unitary representations

Let the coefficients of a family of strongly continuous unitary
representations of a compact Hausdorff group be a separating,
multiplicative, conjugation-stable system containing one. The ranges
of the bounded intertwiners from that family have dense span in every
strongly continuous unitary representation.

Indeed, a vector orthogonal to those ranges annihilates all averaged
rank-one operators. Its diagonal coefficient is then orthogonal in
Haar L² to the original coefficient system. Uniform density forces the
diagonal coefficient to vanish, and at the identity this detects the
vector's squared norm.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace SuperHilbert.CoefficientSystem

variable {G ι : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℂ (V i)]
  {ρ : ∀ i, G →* (V i ≃ₗᵢ[ℂ] V i)} (h : CoefficientSystem V ρ)

include h

/-- Orthogonality to the coefficient system detects the zero continuous
function for any finite measure with full support. -/
theorem eq_zero_of_integral_coefficients [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] (p : C(G, ℂ))
    (hp : ∀ i (x y : V i), (∫ g, star (inner ℂ x (ρ i g y)) * p g ∂μ) = 0) :
    p = 0 := by
  let T : C(G, ℂ) →L[ℂ] Lp ℂ 2 μ := ContinuousMap.toLp 2 μ ℂ
  let L := (innerSL ℂ (T p)).comp T
  have hle : Submodule.span ℂ (coefficients V ρ) ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro f ⟨i,x,y,hxy⟩
    change inner ℂ (T p) (T f) = 0
    rw [inner_eq_zero_symm, ContinuousMap.inner_toLp]
    refine Eq.trans ?_ (hp i x y)
    apply integral_congr_ae
    filter_upwards with g
    rw [hxy, mul_comm]
    rfl
  have he := Submodule.topologicalClosure_minimal _ hle L.isClosed_ker
  rw [h.span_dense] at he
  apply ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) μ
  rw [map_zero]
  exact inner_self_eq_zero.mp (show inner ℂ (T p) (T p) = 0 from he (Submodule.mem_top : p ∈ ⊤))

variable [T2Space G] [IsTopologicalGroup G]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  (σ : G →* (W ≃ₗᵢ[ℂ] W)) (hσ : ∀ x, Continuous (fun g => σ g x))

include hσ

theorem zero_of_intertwiner_orthogonal (w : W)
    (hw : ∀ i (T : V i →L[ℂ] W), (∀ g y, T (ρ i g y) = σ g (T y)) →
      ∀ y, inner ℂ w (T y) = 0) : w = 0 := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haar
  let p : C(G, ℂ) := ⟨fun g => inner ℂ w (σ g w), continuous_const.inner (hσ w)⟩
  have hz : p = 0 := by
    apply h.eq_zero_of_integral_coefficients μ p
    intro i x y
    exact (rankOneAverage_inner (ρ i) σ (h.continuous i) hσ μ y w x w).symm.trans
      (hw i _ (rankOneAverage_intertwines (ρ i) σ (h.continuous i) hσ μ y w) x)
  have h1 : inner ℂ w (σ 1 w) = 0 := congrArg (fun f : C(G, ℂ) => f 1) hz
  rw [map_one] at h1
  exact inner_self_eq_zero.mp h1

/-- Intertwiners out of the original family generate the representation,
including arbitrary multiplicities. -/
theorem intertwiner_dense :
    Dense (Submodule.span ℂ {x : W | ∃ i, ∃ T : V i →L[ℂ] W,
      (∀ g y, T (ρ i g y) = σ g (T y)) ∧ ∃ y, T y = x} : Set W) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff]
  apply (Submodule.eq_bot_iff _).mpr
  intro w hw
  apply h.zero_of_intertwiner_orthogonal σ hσ w
  intro i T hT y
  refine Submodule.inner_left_of_mem_orthogonal ?_ hw
  exact Submodule.subset_span ⟨i,T,hT,y,rfl⟩

theorem exists_intertwiner [Nontrivial W] :
    ∃ i, ∃ T : V i →L[ℂ] W, T ≠ 0 ∧ ∀ g x, T (ρ i g x) = σ g (T x) := by
  by_contra hnone
  obtain ⟨w,hw⟩ := exists_ne (0 : W)
  apply hw
  apply h.zero_of_intertwiner_orthogonal σ hσ w
  intro i T hT y
  have hz : T = 0 := by_contra fun hn => hnone ⟨i,T,hn,hT⟩
  rw [hz]
  exact inner_zero_right _

end SuperHilbert.CoefficientSystem
