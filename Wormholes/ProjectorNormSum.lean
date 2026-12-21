module

public import Wormholes.ProjectorTraceInequality

/-!
# Squared Hilbert norms under finite projection decompositions

The Hilbert representative of a projection splits orthogonally under any
finite orthogonal decomposition of that projection. Its squared norm is
therefore the sum of the squared norms of the resulting representatives.
-/

@[expose] public noncomputable section

namespace Wormholes.TracePairingData

variable {Closed Obj : Type*} [Star Closed] [CommMonoid Closed] [TopologicalSpace Closed]
  {reflection : ReflectionData Closed Obj} {bordisms : TracePairingData reflection}

/-- A finite orthogonal decomposition of a represented projection decomposes
the squared Hilbert norm of its representative. -/
theorem norm_sq_eq_sum_projection (partitionFunction : PartitionFunction reflection) (traceFolds :
    bordisms.TraceFolds)
    (cylinders : bordisms.CylinderSemigroup) {A : Obj} {leftFamily₁ : bordisms.LeftFamily partitionFunction A A}
    (hp : IsProjector partitionFunction traceFolds leftFamily₁) {a : bordisms.HSHom partitionFunction A A}
    (ha : regularL partitionFunction traceFolds a = leftFamily₁)
      (s : Finset (bordisms.LeftFamily partitionFunction A A))
    (hs : ∀ leftFamily₂ ∈ s, MinimalProjector partitionFunction traceFolds leftFamily₂ ∧
      Under leftFamily₂ leftFamily₁)
    (horth : (s : Set (bordisms.LeftFamily partitionFunction A A)).Pairwise Orthogonal)
    (hsum : ∑ leftFamily₂ ∈ s, leftFamily₂ = leftFamily₁) :
    ‖a‖ ^ 2 = ∑ leftFamily₂ ∈ s, ‖leftFamily₂ A a‖ ^ 2 := by
  classical
  have hfixed : leftFamily₁ A a = a := by
    apply regularL_injective partitionFunction traceFolds cylinders
    exact (projector_subvector partitionFunction traceFolds hp hp.under_self hp ha).trans ha.symm
  have hsplit : ∑ leftFamily₂ ∈ s, leftFamily₂ A a = a := by
    calc
      _ = (∑ leftFamily₂ ∈ s, leftFamily₂) A a := by simp only [Finset.sum_apply, sum_apply]
      _ = a := by rw [hsum, hfixed]
  have hzero (leftFamily₂ : bordisms.LeftFamily partitionFunction A A) (hq : leftFamily₂ ∈ s)
      (leftFamily₃ : bordisms.LeftFamily partitionFunction A A) (hr : leftFamily₃ ∈ s)
        (hqr : leftFamily₂ ≠ leftFamily₃) :
      inner ℂ (leftFamily₂ A a) (leftFamily₃ A a) = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_right, (hs leftFamily₂ hq).1.1.self,
      horth hq hr hqr A a, inner_zero_right]
  have hcomplex : (‖a‖ : ℂ) ^ 2 = ∑ leftFamily₂ ∈ s, (‖leftFamily₂ A a‖ : ℂ) ^ 2 := by
    calc
      _ = inner ℂ (∑ leftFamily₂ ∈ s, leftFamily₂ A a) (∑ leftFamily₂ ∈ s, leftFamily₂ A a) := by
        rw [hsplit, inner_self_eq_norm_sq_to_K]
        rfl
      _ = _ := by
        rw [sum_inner]
        apply Finset.sum_congr rfl
        intro leftFamily₂ hq
        rw [inner_sum, Finset.sum_eq_single_of_mem leftFamily₂ hq]
        · exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (leftFamily₂ A a)
        · intro leftFamily₃ hr hrq
          exact hzero leftFamily₂ hq leftFamily₃ hr hrq.symm
  exact_mod_cast hcomplex

end Wormholes.TracePairingData
