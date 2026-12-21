module

public import Wormholes.MinimalRealization
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.Analysis.InnerProductSpace.Completion

/-!
# Hilbert tensor products and bilinear factorizations

The Hilbert tensor product used here is the completion of Mathlib's algebraic
complex tensor product with its canonical inner product. A continuous bilinear
map with product inner products and dense span determines, and is determined by,
a unitary from this completed tensor product.
-/

@[expose] public noncomputable section

open scoped TensorProduct

namespace Wormholes

variable (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The completion of the algebraic complex inner product tensor product. -/
abbrev HilbertTensor := UniformSpace.Completion (E ⊗[ℂ] F)

namespace HilbertTensor

variable {E F}

/-- The canonical continuous bilinear map to the Hilbert tensor product. -/
def pure : E →L[ℂ] F →L[ℂ] HilbertTensor E F :=
  (ContinuousLinearMap.compL ℂ F (E ⊗[ℂ] F) (HilbertTensor E F)
    UniformSpace.Completion.toComplL).comp (TensorProduct.mkL ℂ E F)

@[simp]
theorem pure_apply (x : E) (y : F) :
    pure x y = ((x ⊗ₜ[ℂ] y : E ⊗[ℂ] F) : HilbertTensor E F) := rfl

@[simp]
theorem pure_inner (x x' : E) (y y' : F) :
    inner ℂ (pure x y) (pure x' y') = inner ℂ x x' * inner ℂ y y' := by
  simp only [pure_apply, UniformSpace.Completion.inner_coe, TensorProduct.inner_tmul]

/-- Finite sums of canonical pure tensors are dense in the completion. -/
theorem pure_dense :
    (Submodule.span ℂ {pure x y | (x : E) (y : F)}).topologicalClosure = ⊤ := by
  apply Submodule.eq_top_iff'.mpr
  intro z
  induction z using UniformSpace.Completion.induction_on with
  | hp =>
    exact Submodule.isClosed_topologicalClosure
      (Submodule.span ℂ {pure x y | (x : E) (y : F)})
  | ih z =>
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
        exact (Submodule.span ℂ {pure x y | (x : E) (y : F)}).le_topologicalClosure
          (Submodule.subset_span ⟨x, y, rfl⟩)
    | add a b ha hb =>
        simpa only [UniformSpace.Completion.coe_add] using
          Submodule.add_mem _ ha hb

theorem pure_range :
    Set.range (fun p : E × F => pure p.1 p.2) = {pure x y | (x : E) (y : F)} := by
  ext z
  simp only [Set.mem_range, Set.mem_ofPred_eq, Prod.exists]

theorem ext_on_pure {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f g : HilbertTensor E F →L[ℂ] G}
    (h : ∀ x y, f (pure x y) = g (pure x y)) : f = g := by
  apply ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr pure_dense)
  rintro _ ⟨x, y, rfl⟩
  exact h x y

end HilbertTensor

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Bilinear Hilbert factorization data, without geometric or functorial data. -/
structure HilbertPair where
  pure : E →L[ℂ] F →L[ℂ] H
  pure_inner : ∀ (x x' : E) (y y' : F),
    inner ℂ (pure x y) (pure x' y') = inner ℂ x x' * inner ℂ y y'
  pure_dense :
    (Submodule.span ℂ {pure x y | (x : E) (y : F)}).topologicalClosure = ⊤

namespace HilbertPair

variable {E F H}

@[ext]
theorem ext {V W : HilbertPair E F H} (h : ∀ x y, V.pure x y = W.pure x y) : V = W := by
  have hp : V.pure = W.pure := by ext x y; exact h x y
  cases V
  cases W
  cases hp
  rfl

private theorem pure_range (V : HilbertPair E F H) :
    Set.range (fun p : E × F => V.pure p.1 p.2) =
      {V.pure x y | (x : E) (y : F)} := by
  ext z
  simp only [Set.mem_range, Set.mem_ofPred_eq, Prod.exists]

/-- The unitary determined by a bilinear factorization. -/
def toUnitary [CompleteSpace H] (V : HilbertPair E F H) : HilbertTensor E F ≃ₗᵢ[ℂ] H :=
  LinearIsometryEquiv.ofSurjective
    (kernelRealizationIsometry (fun p : E × F => HilbertTensor.pure p.1 p.2)
      (fun p : E × F => V.pure p.1 p.2)
      (by rw [HilbertTensor.pure_range]; exact HilbertTensor.pure_dense)
      (fun p q => (HilbertTensor.pure_inner _ _ _ _).trans (V.pure_inner _ _ _ _).symm))
    (kernelRealizationIsometry_surjective _ _
      (by rw [HilbertTensor.pure_range]; exact HilbertTensor.pure_dense)
      (by rw [pure_range]; exact V.pure_dense) _)

@[simp]
theorem toUnitary_pure [CompleteSpace H] (V : HilbertPair E F H) (x : E) (y : F) :
    V.toUnitary (HilbertTensor.pure x y) = V.pure x y :=
  kernelRealizationIsometry_apply _ _
    (by rw [HilbertTensor.pure_range]; exact HilbertTensor.pure_dense)
    (fun p q => (HilbertTensor.pure_inner _ _ _ _).trans (V.pure_inner _ _ _ _).symm) (x, y)

/-- A unitary supplies continuous bilinear pure tensors with dense span. -/
def ofUnitary (U : HilbertTensor E F ≃ₗᵢ[ℂ] H) : HilbertPair E F H where
  pure := (ContinuousLinearMap.compL ℂ F (HilbertTensor E F) H
    U.toContinuousLinearEquiv.toContinuousLinearMap).comp HilbertTensor.pure
  pure_inner x x' y y' := by
    change inner ℂ (U (HilbertTensor.pure x y)) (U (HilbertTensor.pure x' y')) = _
    rw [U.inner_map_map, HilbertTensor.pure_inner]
  pure_dense := by
    change (Submodule.span ℂ
      {U (HilbertTensor.pure x y) | (x : E) (y : F)}).topologicalClosure = ⊤
    let M := (Submodule.span ℂ
      {U (HilbertTensor.pure x y) | (x : E) (y : F)}).topologicalClosure
    have hs : Submodule.span ℂ {HilbertTensor.pure x y | (x : E) (y : F)} ≤
        M.comap U.toLinearEquiv.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x, y, rfl⟩
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x, y, rfl⟩)
    have hc : IsClosed (M.comap U.toLinearEquiv.toLinearMap : Set (HilbertTensor E F)) :=
      (Submodule.isClosed_topologicalClosure _).preimage U.continuous
    have ht : ⊤ ≤ M.comap U.toLinearEquiv.toLinearMap := by
      simpa only [HilbertTensor.pure_dense] using
        (Submodule.span ℂ {HilbertTensor.pure x y | (x : E) (y : F)}).topologicalClosure_minimal hs hc
    apply top_unique
    intro z _
    change z ∈ M
    have hz : U (U.symm z) ∈ M :=
      ht (Submodule.mem_top : U.symm z ∈ (⊤ : Submodule ℂ (HilbertTensor E F)))
    simpa only [U.apply_symm_apply] using hz

@[simp]
theorem ofUnitary_pure (U : HilbertTensor E F ≃ₗᵢ[ℂ] H) (x : E) (y : F) :
    (ofUnitary U).pure x y = U (HilbertTensor.pure x y) := rfl

@[simp]
theorem ofUnitary_toUnitary [CompleteSpace H] (V : HilbertPair E F H) :
    ofUnitary V.toUnitary = V := by
  ext x y
  exact V.toUnitary_pure x y

@[simp]
theorem toUnitary_ofUnitary [CompleteSpace H] (U : HilbertTensor E F ≃ₗᵢ[ℂ] H) :
    (ofUnitary U).toUnitary = U := by
  have heq : (ofUnitary U).toUnitary.toContinuousLinearEquiv.toContinuousLinearMap =
      U.toContinuousLinearEquiv.toContinuousLinearMap := by
    apply HilbertTensor.ext_on_pure
    intro x y
    exact (ofUnitary U).toUnitary_pure x y
  ext z
  exact congrArg (fun f : HilbertTensor E F →L[ℂ] H => f z) heq

/-- Bilinear factorization data are equivalent to a unitary from the Hilbert
tensor product. This equivalence is valid in arbitrary, independent universes. -/
def unitaryEquiv [CompleteSpace H] :
    HilbertPair E F H ≃ (HilbertTensor E F ≃ₗᵢ[ℂ] H) where
  toFun := toUnitary
  invFun := ofUnitary
  left_inv := ofUnitary_toUnitary
  right_inv := toUnitary_ofUnitary

end HilbertPair
end Wormholes
