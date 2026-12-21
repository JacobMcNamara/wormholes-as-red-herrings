module

public import Wormholes.HilbertPair

/-!
# Orthogonal families of Hilbert tensor pairs

A family of pairings with the tensor-product Gram kernel on each summand,
orthogonality between summands and dense total span identifies its target
with the Hilbert direct sum of the completed tensor products.
-/

@[expose] public noncomputable section

open scoped Classical

namespace Wormholes

variable {ι : Type*} (E : ι → Type*) (F : ι → Type*)
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℂ (F i)]

/-- A pure tensor in a single summand of the Hilbert sum. -/
def singlePureTensor (d : Σ i, E i × F i) :
    lp (fun i => HilbertTensor (E i) (F i)) 2 :=
  lp.single 2 d.1 (HilbertTensor.pure d.2.1 d.2.2)

/-- The single pure tensors have dense linear span, even for arbitrary
index types and incomplete tensor factors. -/
theorem singlePureTensor_dense :
    (Submodule.span ℂ (Set.range (singlePureTensor E F))).topologicalClosure = ⊤ := by
  let M := (Submodule.span ℂ (Set.range (singlePureTensor E F))).topologicalClosure
  have hc : IsClosed (M : Set (lp (fun i => HilbertTensor (E i) (F i)) 2)) :=
    Submodule.isClosed_topologicalClosure _
  have hsingle (i : ι) (z : HilbertTensor (E i) (F i)) :
      lp.single 2 i z ∈ M := by
    let u := lp.singleContinuousLinearMap ℂ (fun j => HilbertTensor (E j) (F j)) 2 i
    have hle : Submodule.span ℂ {HilbertTensor.pure x y | (x : E i) (y : F i)} ≤
        M.comap u.toLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x, y, rfl⟩
      exact Submodule.le_topologicalClosure _
        (Submodule.subset_span ⟨⟨i, x, y⟩, rfl⟩)
    have ht := Submodule.topologicalClosure_minimal _ hle (hc.preimage u.continuous)
    rw [HilbertTensor.pure_dense] at ht
    exact ht (Submodule.mem_top : z ∈ (⊤ : Submodule ℂ (HilbertTensor (E i) (F i))))
  apply Submodule.eq_top_iff'.mpr
  intro v
  apply hc.mem_of_tendsto (lp.hasSum_single ENNReal.ofNat_ne_top v)
  exact Filter.Eventually.of_forall fun t => M.sum_mem fun i _ => hsingle i (v i)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (p : ∀ i, E i → F i → H)
  (hgram : ∀ i (x x' : E i) (y y' : F i),
    inner ℂ (p i x y) (p i x' y') = inner ℂ x x' * inner ℂ y y')
  (ho : ∀ i j, i ≠ j → ∀ (x : E i) (y : F i) (x' : E j) (y' : F j),
    inner ℂ (p i x y) (p j x' y') = 0)

include hgram ho in
theorem singlePureTensor_gram (a b : Σ i, E i × F i) :
    inner ℂ (singlePureTensor E F a) (singlePureTensor E F b) =
      inner ℂ (p a.1 a.2.1 a.2.2) (p b.1 b.2.1 b.2.2) := by
  rcases a with ⟨i, x, y⟩
  rcases b with ⟨j, x', y'⟩
  by_cases h : i = j
  · subst j
    simp only [singlePureTensor, lp.inner_single_left, lp.single_apply_self,
      HilbertTensor.pure_inner, hgram]
  · simp only [singlePureTensor, lp.inner_single_left, lp.single_apply_ne _ _ _ h,
      inner_zero_right, ho i j h]

variable [CompleteSpace H]
  (hd : (Submodule.span ℂ (Set.range (fun d : Σ i, E i × F i =>
    p d.1 d.2.1 d.2.2))).topologicalClosure = ⊤)

/-- The unitary determined by orthogonal pairings with dense total span.
Linearity and continuity of the original pairings are consequences of the
Gram identities and the construction. -/
def orthogonalHilbertPairs :
    lp (fun i => HilbertTensor (E i) (F i)) 2 ≃ₗᵢ[ℂ] H :=
  LinearIsometryEquiv.ofSurjective
    (kernelRealizationIsometry (singlePureTensor E F)
      (fun d : Σ i, E i × F i => p d.1 d.2.1 d.2.2)
      (singlePureTensor_dense E F) (singlePureTensor_gram E F p hgram ho))
    (kernelRealizationIsometry_surjective _ _ (singlePureTensor_dense E F) hd _)

@[simp] theorem orthogonalHilbertPairs_pure (i : ι) (x : E i) (y : F i) :
    orthogonalHilbertPairs E F p hgram ho hd (lp.single 2 i (HilbertTensor.pure x y)) =
      p i x y :=
  kernelRealizationIsometry_apply (singlePureTensor E F)
    (fun d : Σ i, E i × F i => p d.1 d.2.1 d.2.2) (singlePureTensor_dense E F)
    (singlePureTensor_gram E F p hgram ho) ⟨i, x, y⟩

end Wormholes
