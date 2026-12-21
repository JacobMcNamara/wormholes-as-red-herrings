module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.WeakDual

/-!
# Weak-star compactness with a specified predual

A norm-preserving linear identification of a space with a dual lets us
apply Banach–Alaoglu without changing the space's topology. In particular,
uniformly bounded solutions of finite rectangles of weak-star closed
conditions give a simultaneous solution with the same bound.
-/

public section

open Filter

namespace WStar

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [Norm F]
  (e : F ≃ₗ[ℂ] StrongDual ℂ E) (he : ∀ f, ‖e f‖ = ‖f‖)

include he

/-- Banach–Alaoglu transported along a norm-preserving dual identification. -/
theorem isCompact_weak_ball (M : ℝ) :
    IsCompact {φ : WeakDual ℂ E | ‖e.symm (WeakDual.toStrongDual φ)‖ ≤ M} := by
  have hnorm (φ : WeakDual ℂ E) : ‖e.symm φ.toStrongDual‖ = ‖φ.toStrongDual‖ := by
    rw [← he, e.apply_symm_apply]
  simpa only [Set.preimage, Metric.mem_closedBall, dist_zero_right, hnorm] using
    (WeakDual.isCompact_closedBall (0 : StrongDual ℂ E) M)

/-- A frequently bounded family has a weak-star cluster point of the same bound. -/
theorem exists_weak_mapClusterPt_of_frequently {α : Type*} (g : α → F) (ℓ : Filter α)
    {M : ℝ} (hg : ∃ᶠ a in ℓ, ‖g a‖ ≤ M) :
    ∃ f : F, ‖f‖ ≤ M ∧ MapClusterPt (StrongDual.toWeakDual (e f)) ℓ
      (fun t => StrongDual.toWeakDual (e (g t))) := by
  obtain ⟨φ, hφ, h⟩ := (isCompact_weak_ball e he M).exists_mapClusterPt_of_frequently
    (l := ℓ) (f := fun t => StrongDual.toWeakDual (e (g t))) (by
      change ∃ᶠ t in ℓ, ‖e.symm (e (g t))‖ ≤ M
      simpa only [LinearEquiv.symm_apply_apply] using hg)
  refine ⟨e.symm φ.toStrongDual, hφ, ?_⟩
  rw [e.apply_symm_apply]
  exact h

/-- Weak-star closed conditions indexed by a rectangle hold simultaneously if
every finite rectangle admits a solution with a common norm bound. -/
theorem exists_of_finite_rectangles {ι κ : Type*} (P : ι → κ → F → Prop)
    (hc : ∀ i j, IsClosed {φ : WeakDual ℂ E | P i j (e.symm (WeakDual.toStrongDual φ))})
    (g : Finset ι × Finset κ → F) {M : ℝ} (hg : ∀ r, ‖g r‖ ≤ M)
    (h : ∀ s t i j, i ∈ s → j ∈ t → P i j (g (s, t))) :
    ∃ f : F, ‖f‖ ≤ M ∧ ∀ i j, P i j f := by
  classical
  obtain ⟨f, hnorm, hf⟩ := exists_weak_mapClusterPt_of_frequently e he g atTop
    (Eventually.of_forall hg).frequently
  refine ⟨f, hnorm, fun i j => ?_⟩
  have hmem := (hc i j).mem_of_mapClusterPt hf (by
    filter_upwards [eventually_ge_atTop (({i}, {j}) : Finset ι × Finset κ)] with r hr
    change P i j (e.symm (e (g r)))
    rw [e.symm_apply_apply]
    exact h r.1 r.2 i j (hr.1 (Finset.mem_singleton_self i)) (hr.2 (Finset.mem_singleton_self j)))
  change P i j (e.symm (e f)) at hmem
  rwa [e.symm_apply_apply] at hmem

end WStar
