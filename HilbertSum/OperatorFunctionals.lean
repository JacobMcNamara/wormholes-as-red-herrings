module

public import HilbertSum.WeakStarLimit
public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Ultraweak continuity from vector functionals

Pullback by a bounded linear operator is norm-continuous on the dual.
The weak-star continuous functionals on the dual of a Banach space
form a norm-closed subspace of its bidual. It therefore suffices to
check continuity on vector functionals to obtain continuity on their
norm-closed linear span.
-/

@[expose] public noncomputable section

namespace HilbertSum

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

/-- Evaluation of a matrix coefficient on the space of bounded operators. -/
def operatorCoeff (x : X) (y : Y) : StrongDual ℂ (X →L[ℂ] Y) :=
  (innerSL ℂ y).comp (ContinuousLinearMap.apply ℂ Y x)

@[simp] theorem operatorCoeff_apply (x : X) (y : Y) (T : X →L[ℂ] Y) :
    operatorCoeff x y T = inner ℂ y (T x) := rfl

variable (X Y) in
/-- The norm-closed linear span of vector functionals on the operator space. -/
def operatorFunctionals : Submodule ℂ (StrongDual ℂ (X →L[ℂ] Y)) :=
  (Submodule.span ℂ {f | ∃ (x : X) (y : Y), f = operatorCoeff x y}).topologicalClosure

theorem operatorCoeff_mem (x : X) (y : Y) : operatorCoeff x y ∈ operatorFunctionals X Y :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x, y, rfl⟩)

/-- For a bounded linear map out of a dual Banach space, continuity
against matrix coefficients implies continuity against the whole
norm-closed span, on the full weak-star domain. -/
theorem continuous_ultraweak_of_coeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (L : StrongDual ℂ E →L[ℂ] (X →L[ℂ] Y))
    (hc : ∀ x y, Continuous fun φ : WeakDual ℂ E =>
      inner ℂ y (L (WeakDual.toStrongDual φ) x))
    (f : operatorFunctionals X Y) :
    Continuous fun φ : WeakDual ℂ E => f.val (L (WeakDual.toStrongDual φ)) := by
  let C : Set (StrongDual ℂ (X →L[ℂ] Y)) :=
    {g | Continuous fun φ : WeakDual ℂ E => g (L (WeakDual.toStrongDual φ))}
  have hclosed : IsClosed C :=
    (isClosed_weakDual_continuous E).preimage
      (ContinuousLinearMap.precomp ℂ L).continuous
  have hspan : (Submodule.span ℂ {g | ∃ (x : X) (y : Y), g = operatorCoeff x y} :
      Set (StrongDual ℂ (X →L[ℂ] Y))) ⊆ C := by
    intro g hg
    change Continuous fun φ : WeakDual ℂ E => g (L (WeakDual.toStrongDual φ))
    induction hg using Submodule.span_induction with
    | mem g h =>
      obtain ⟨x, y, rfl⟩ := h
      exact hc x y
    | zero => exact continuous_const
    | add _ _ _ _ ha hb => exact ha.add hb
    | smul c _ _ ha => exact ha.const_smul c
  exact closure_minimal hspan hclosed f.property

end HilbertSum
