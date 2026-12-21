module

public import WStar.HilbertPresentation
public import WStar.WeakLimit
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Strong convergence and the Hilbert space predual

For a countably generated filter, convergence on vectors gives
weak-star convergence without a separate operator bound. Apply the
uniform boundedness principle along each convergent sequence.
-/

@[expose] public noncomputable section

open Filter TauCeti CategoryTheory
open scoped Topology

namespace WStar.Hilbert

universe v

variable {X Y : HilbertCat.{0,v} ℂ} {α : Type*} {l : Filter α}
  {g : α → (X ⟶ Y)} {f : X ⟶ Y}

theorem tendsto_weak_of_bounded_strong {M : ℝ} (hm : 0 ≤ M) (hb : ∀ᶠ t in l, ‖g t‖ ≤ M)
    (h : ∀ x : X, Tendsto (fun t => g t x) l (𝓝 (f x))) :
    Tendsto (fun t => presentation.weak (g t)) l (𝓝 (presentation.weak f)) := by
  refine OperatorPredual.tendsto_evaluate_of_coefficients_eventually (operators X Y)
    (singleton X Y) (g := g) (g₀ := f) hm hb ?_
  intro _ x y
  exact tendsto_const_nhds.inner (h x)

/-- In particular this applies to the right-hand limit at zero of a family
of positive-time cylinder operators. -/
theorem tendsto_weak_of_strong [l.IsCountablyGenerated]
    (h : ∀ x : X, Tendsto (fun t => g t x) l (𝓝 (f x))) :
    Tendsto (fun t => presentation.weak (g t)) l (𝓝 (presentation.weak f)) := by
  apply tendsto_of_seq_tendsto
  intro u hu
  obtain ⟨M, hM⟩ := banach_steinhaus (g := fun n => (g (u n) : X →L[ℂ] Y)) fun x => by
    obtain ⟨M, hM⟩ := ((h x).comp hu).norm.bddAbove_range
    exact ⟨M, fun i => hM ⟨i, rfl⟩⟩
  exact tendsto_weak_of_bounded_strong (g := g ∘ u) ((norm_nonneg _).trans (hM 0))
    (Eventually.of_forall hM) (fun x => (h x).comp hu)

end WStar.Hilbert
