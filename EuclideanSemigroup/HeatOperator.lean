module

public import EuclideanSemigroup.Hamiltonian
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Recovering a Hamiltonian from the heat operators

For a common energy basis, boundedness at time one gives a uniform
lower bound on the energies. Taking the negative logarithm by the
eigenbasis functional calculus recovers the same unbounded operator
for any choice of the common basis.
-/

@[expose] public noncomputable section

namespace EuclideanSemigroup

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Boundedness at one positive time suffices even when the Hilbert
space is zero, in which case the estimate has no indices to check. -/
theorem energy_lower_le {ι : Type*} (T : E →L[ℂ] E) (b : HilbertBasis ι ℂ E)
    (energy : ι → ℝ) (h : ∀ i, T (b i) = (Real.exp (-1 * energy i) : ℂ) • b i)
    (i : ι) : -Real.log ‖T‖ ≤ energy i := by
  have ht := T.le_opNorm (b i)
  rw [h i, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    b.orthonormal.norm_eq_one, mul_one, mul_one, neg_one_mul] at ht
  have he := Real.log_le_log (Real.exp_pos _) ht
  rw [Real.log_exp] at he
  exact neg_le.mp he

/-- Recover the spectral exponential as an operator identity on every vector. -/
theorem exists_hamiltonian_of_basis {ι : Type u} (T : ℝ → E →L[ℂ] E)
    (b : HilbertBasis ι ℂ E) (energy : ι → ℝ)
    (h : ∀ i t, 0 < t → T t (b i) = (Real.exp (-t * energy i) : ℂ) • b i) :
    ∃ H : Hamiltonian E, H.lower = -Real.log ‖T 1‖ ∧ ∀ t (ht : 0 < t), T t = H.heat t ht.le := by
  let H : Hamiltonian E := ⟨ι, b, energy, -Real.log ‖T 1‖,
    energy_lower_le (T 1) b energy (fun i => h i 1 one_pos)⟩
  exact ⟨H, rfl, fun t ht => H.eq_heat t ht.le _ (fun i => h i t ht)⟩

namespace Hamiltonian

variable [CompleteSpace E] {H K : Hamiltonian E}

theorem heat_congr (h : H.operator = K.operator) (t : ℝ) (ht : 0 ≤ t) :
    H.heat t ht = K.heat t ht := by
  have e : ∀ i, ∃ hi : K.basis i ∈ H.operator.domain,
      H.operator ⟨K.basis i, hi⟩ = (K.energy i : ℂ) • K.basis i := by
    rw [h]
    exact K.eigenvector
  have he := (H.heat_toPMap e t ht).trans (K.heat_toPMap K.eigenvector t ht).symm
  exact ContinuousLinearMap.ext fun x => LinearPMap.congr_fun he (x := x)
    (Submodule.mem_top : x ∈ (⊤ : Submodule ℂ E)) Submodule.mem_top

/-- The heat operator at time one determines the Hamiltonian, including
its domain. The negative logarithm is used only on positive eigenvalues. -/
theorem operator_eq_of_heat_one (h : H.heat 1 one_pos.le = K.heat 1 one_pos.le) :
    H.operator = K.operator := by
  let T := (H.heat 1 one_pos.le).toLinearMap.toPMap ⊤
  have ht : IsSelfAdjoint T := by
    unfold T
    rw [H.heat_toPMap H.eigenvector]
    apply H.basis.isSelfAdjoint_diagonalPMap
    funext i
    exact Complex.conj_ofReal _
  have e (i : H.Index) : ∃ hi : H.basis i ∈ T.domain,
      T ⟨H.basis i, hi⟩ = (Real.exp (-1 * H.energy i) : ℂ) • H.basis i :=
    ⟨Submodule.mem_top, H.heat_basis 1 one_pos.le i⟩
  have f (i : K.Index) : ∃ hi : K.basis i ∈ T.domain,
      T ⟨K.basis i, hi⟩ = (Real.exp (-1 * K.energy i) : ℂ) • K.basis i :=
    ⟨Submodule.mem_top, (DFunLike.congr_fun h _).trans (K.heat_basis 1 one_pos.le i)⟩
  have hlog := ht.isFormalAdjoint.diagonalPMap_eq_diagonalPMap
    (lam := fun i => Real.exp (-1 * H.energy i)) (lam' := fun i => Real.exp (-1 * K.energy i)) e f
    (fun x => ((-Real.log x : ℝ) : ℂ))
  simpa only [operator, Real.log_exp, neg_one_mul, neg_neg] using hlog

end Hamiltonian
end EuclideanSemigroup
