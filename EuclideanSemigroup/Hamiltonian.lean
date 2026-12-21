module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Diagonal
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.InnerProductSpace.Parseval

/-!
# Pure point Hamiltonians

Use the maximal square-summability domain for the real diagonal operator.
An energy lower bound makes the exponential a bounded operator for every
nonnegative time. The eigenbasis functional calculus identifies it on the
entire Hilbert space and proves independence of the chosen basis.
-/

@[expose] public noncomputable section

open scoped lp ENNReal

namespace EuclideanSemigroup

universe u

/-- Spectral data of a bounded-below Hamiltonian with a complete eigenbasis. -/
structure Hamiltonian (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  Index : Type u
  basis : HilbertBasis Index ℂ E
  energy : Index → ℝ
  lower : ℝ
  lower_le : ∀ i, lower ≤ energy i

namespace Hamiltonian

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (H : Hamiltonian E)

/-- The possibly unbounded operator on its maximal domain. -/
def operator : E →ₗ.[ℂ] E := H.basis.diagonalPMap fun i => (H.energy i : ℂ)

theorem mem_domain_iff (x : E) : x ∈ H.operator.domain ↔
    Summable fun i => ‖(H.energy i : ℂ) * inner ℂ (H.basis i) x‖ ^ 2 :=
  H.basis.mem_diagonalPMap_domain_iff _

theorem dense_domain : Dense (H.operator.domain : Set E) :=
  H.basis.dense_diagonalPMap_domain _

theorem eigenvector (i : H.Index) :
    ∃ h : H.basis i ∈ H.operator.domain,
      H.operator ⟨H.basis i, h⟩ = (H.energy i : ℂ) • H.basis i :=
  ⟨H.basis.self_mem_diagonalPMap_domain _ i, H.basis.diagonalPMap_apply_self _ i⟩

theorem selfAdjoint [CompleteSpace E] : IsSelfAdjoint H.operator := by
  apply H.basis.isSelfAdjoint_diagonalPMap
  funext i
  exact Complex.conj_ofReal _

/-- The quadratic form on the full operator domain is bounded below. -/
theorem boundedBelow (x : H.operator.domain) :
    H.lower * ‖(x : E)‖ ^ 2 ≤ (inner ℂ (x : E) (H.operator x)).re := by
  refine hasSum_le ?_ ((H.basis.hasSum_norm_sq_inner (x : E)).mul_left H.lower)
    ((H.basis.hasSum_inner_mul_inner (x : E) (H.operator x)).mapL Complex.reCLM)
  intro i
  change _ ≤ (inner ℂ (x : E) (H.basis i) * inner ℂ (H.basis i) (H.operator x)).re
  have he : inner ℂ (H.basis i) (H.operator x) =
      (H.energy i : ℂ) * inner ℂ (H.basis i) (x : E) :=
    H.basis.inner_diagonalPMap_apply _ x i
  rw [he, ← inner_conj_symm (x : E) (H.basis i),
    mul_comm _ (_ * _), mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_right (H.lower_le i) (sq_nonneg _)

/-- The spectral multiplier of the heat operator. -/
def weights (t : ℝ) (ht : 0 ≤ t) : ℓ^∞(H.Index, ℂ) :=
  ⟨fun i => (Real.exp (-t * H.energy i) : ℂ), by
    refine memℓp_infty ⟨Real.exp (-t * H.lower), ?_⟩
    rintro _ ⟨i,rfl⟩
    change ‖(Real.exp (-t * H.energy i) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (H.lower_le i) (neg_nonpos.mpr ht))⟩

/-- The bounded spectral exponential exp(−tH) for nonnegative time. -/
def heat (t : ℝ) (ht : 0 ≤ t) : E →L[ℂ] E := H.basis.diagonal (H.weights t ht)

theorem heat_basis (t : ℝ) (ht : 0 ≤ t) (i : H.Index) :
    H.heat t ht (H.basis i) = (Real.exp (-t * H.energy i) : ℂ) • H.basis i :=
  H.basis.diagonal_apply_self _ i

theorem hasSum_heat (t : ℝ) (ht : 0 ≤ t) (x : E) :
    HasSum (fun i => ((Real.exp (-t * H.energy i) : ℂ) * inner ℂ (H.basis i) x) • H.basis i)
      (H.heat t ht x) := by
  simp only [← H.basis.repr_apply_apply]
  exact H.basis.hasSum_diagonal (H.weights t ht) x

/-- The spectral exponential agrees with the functional calculus for any
other complete eigenbasis of the same operator. -/
theorem heat_toPMap [CompleteSpace E] {ι : Type*} {b : HilbertBasis ι ℂ E} {a : ι → ℝ}
    (h : ∀ i, ∃ hi : b i ∈ H.operator.domain, H.operator ⟨b i, hi⟩ = (a i : ℂ) • b i)
    (t : ℝ) (ht : 0 ≤ t) :
    (H.heat t ht).toLinearMap.toPMap ⊤ =
      b.diagonalPMap fun i => (Real.exp (-t * a i) : ℂ) :=
  (H.basis.diagonalPMap_eq_toPMap (H.weights t ht)).symm.trans
    (H.selfAdjoint.isFormalAdjoint.diagonalPMap_eq_diagonalPMap H.eigenvector h
      (fun a => (Real.exp (-t * a) : ℂ)))

theorem eq_heat (t : ℝ) (ht : 0 ≤ t) (T : E →L[ℂ] E)
    (h : ∀ i, T (H.basis i) = (Real.exp (-t * H.energy i) : ℂ) • H.basis i) :
    T = H.heat t ht := by
  apply ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr H.basis.dense_span)
  rintro _ ⟨i,rfl⟩
  exact (h i).trans (H.heat_basis t ht i).symm

end Hamiltonian
end EuclideanSemigroup
