module

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.LocallyConvex.WeakDual
public import Mathlib.Analysis.Normed.Group.Quotient

/-!
# Testing weak-star continuity by a separating family

For a norm-bounded linear map between duals, the vectors on which
the transpose lands in the source predual form a closed subspace.
Consequently weak-star continuity may be checked by postcomposing
with any separating family of weak-star continuous linear maps.
This does not require the family to induce the weak-star topology.
-/

@[expose] public noncomputable section

namespace WStar

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A weak-star continuous linear functional is evaluation. -/
theorem weakDual_eval (f : WeakDual 𝕜 E →ₗ[𝕜] 𝕜) :
    Continuous f ↔ ∃ x : E, ∀ φ, φ x = f φ := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := LinearMap.dualEmbedding_surjective (topDualPairing 𝕜 E)
      (⟨f, h⟩ : StrongDual 𝕜 (WeakDual 𝕜 E))
    exact ⟨x, fun φ => congrArg (fun g : StrongDual 𝕜 (WeakDual 𝕜 E) => g φ) hx⟩
  · rintro ⟨x, hx⟩
    rw [← funext hx]
    exact WeakDual.eval_continuous x

private theorem eq_top_of_separating (A : Submodule 𝕜 F) (hc : IsClosed (A : Set F))
    (h : ∀ φ : WeakDual 𝕜 F, (∀ y ∈ A, φ y = 0) → φ = 0) : A = ⊤ := by
  let : IsClosed (A : Set F) := hc
  refine top_unique fun y _ => ?_
  by_contra hy
  have hne : A.mkQL y ≠ 0 := mt (Submodule.Quotient.mk_eq_zero A).mp hy
  obtain ⟨φ, hφ⟩ := SeparatingDual.exists_ne_zero (R := 𝕜) hne
  have he : StrongDual.toWeakDual (φ.comp A.mkQL) = 0 := by
    apply h
    intro z hz
    change φ (Submodule.Quotient.mk z) = 0
    rw [(Submodule.Quotient.mk_eq_zero A).mpr hz, map_zero]
  exact hφ (congrArg (fun ψ : WeakDual 𝕜 F => ψ y) he)

variable [CompleteSpace E] (L : WeakDual 𝕜 E →ₗ[𝕜] WeakDual 𝕜 F)
  {M : ℝ} (hL : ∀ x, ‖(L x).toStrongDual‖ ≤ M * ‖x.toStrongDual‖)

include hL in
/-- If evaluation at the vectors giving continuous tests separates
points of the target dual, then all evaluations are continuous. -/
theorem weakDual_continuous_of_separating
    (h : ∀ φ : WeakDual 𝕜 F, (∀ y, (Continuous fun x => L x y) → φ y = 0) → φ = 0) :
    Continuous L := by
  let T : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 F :=
    (WeakDual.toStrongDual.toLinearMap ∘ₗ L ∘ₗ StrongDual.toWeakDual.toLinearMap).mkContinuous
      M (fun x => hL (StrongDual.toWeakDual x))
  let K : F →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E) :=
    (ContinuousLinearMap.precomp 𝕜 T).comp (NormedSpace.inclusionInDoubleDual 𝕜 F)
  let j := NormedSpace.inclusionInDoubleDualLi 𝕜 (E := E)
  let A := j.toLinearMap.range.comap K.toLinearMap
  have hj := (Isometry.isClosedEmbedding (α := E) (γ := StrongDual 𝕜 (StrongDual 𝕜 E))
    j.isometry).isClosed_range
  have hc : IsClosed (A : Set F) := hj.preimage K.continuous
  have hm (y : F) : y ∈ A ↔ Continuous fun x => L x y := by
    let f : WeakDual 𝕜 E →ₗ[𝕜] 𝕜 :=
      (WeakBilin.eval (topDualPairing 𝕜 F) y).toLinearMap.comp L
    change (∃ z, j z = K y) ↔ Continuous f
    rw [weakDual_eval]
    refine exists_congr fun z => ⟨fun e φ => ?_, fun e => ?_⟩
    · exact congrArg (fun g : StrongDual 𝕜 (StrongDual 𝕜 E) => g φ.toStrongDual) e
    · exact ContinuousLinearMap.ext fun φ => e (StrongDual.toWeakDual φ)
  have ht := eq_top_of_separating A hc fun φ hφ =>
    h φ fun y hy => hφ y ((hm y).mpr hy)
  exact WeakDual.continuous_of_continuous_eval fun y => (hm y).mp (by rw [ht]; trivial)

include hL in
/-- A family of normal maps detecting zero suffices to test normality.
Neither the index type nor the test spaces need to be small. -/
theorem weakDual_continuous_of_family {ι : Type*} {summands : ι → Type*}
    [∀ i, NormedAddCommGroup (summands i)] [∀ i, NormedSpace 𝕜 (summands i)]
    (p : ∀ i, WeakDual 𝕜 F →L[𝕜] WeakDual 𝕜 (summands i))
    (hsep : ∀ φ, (∀ i, p i φ = 0) → φ = 0)
    (h : ∀ i, Continuous fun x => p i (L x)) : Continuous L := by
  apply weakDual_continuous_of_separating L hL
  intro φ hφ
  apply hsep
  intro i
  apply WeakDual.toStrongDual.injective
  apply ContinuousLinearMap.ext
  intro y
  let f := (WeakBilin.eval (topDualPairing 𝕜 (summands i)) y).comp (p i)
  obtain ⟨z, hz⟩ := (weakDual_eval f.toLinearMap).mp f.continuous
  change f.toLinearMap φ = 0
  rw [← hz]
  apply hφ
  simp_rw [hz]
  exact (WeakDual.eval_continuous y).comp (h i)

end WStar
