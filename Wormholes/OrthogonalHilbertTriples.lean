module

public import Wormholes.OrthogonalHilbertPairs

/-!
# Orthogonal families of triple Hilbert tensors

First allow the left leg in a family of pairs to be specified by
generators with dense span. Taking those generators to be pure tensors
gives the corresponding direct sum of triple tensor products.
-/

@[expose] public noncomputable section

open scoped Classical

namespace Wormholes

section Generators

variable {ι : Type*} {A : ι → Type*} {E : ι → Type*} (F : ι → Type*)
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℂ (F i)]

/-- Insert the first leg of a pure tensor in the specified summand. -/
def singleTensorLeft (E : ι → Type*) [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] (i : ι) (y : F i) :
    E i →L[ℂ] lp (fun j => HilbertTensor (E j) (F j)) 2 :=
  (lp.singleContinuousLinearMap ℂ _ 2 i).comp (HilbertTensor.pure.flip y)

variable (v : ∀ i, A i → E i)
  (hv : ∀ i, (Submodule.span ℂ (Set.range (v i))).topologicalClosure = ⊤)

def singleGeneratorTensor (d : Σ i, A i × F i) :
    lp (fun i => HilbertTensor (E i) (F i)) 2 :=
  lp.single 2 d.1 (HilbertTensor.pure (v d.1 d.2.1) d.2.2)

include hv in
theorem singleGeneratorTensor_dense :
    (Submodule.span ℂ (Set.range (singleGeneratorTensor F v))).topologicalClosure = ⊤ := by
  let M := (Submodule.span ℂ (Set.range (singleGeneratorTensor F v))).topologicalClosure
  have hc : IsClosed (M : Set (lp (fun i => HilbertTensor (E i) (F i)) 2)) :=
    Submodule.isClosed_topologicalClosure _
  apply top_unique
  rw [← singlePureTensor_dense E F]
  apply Submodule.topologicalClosure_minimal _ _ hc
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i,x,y⟩, rfl⟩
  let T := singleTensorLeft F E i y
  have hle : Submodule.span ℂ (Set.range (v i)) ≤ M.comap T.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨⟨i,a,y⟩, rfl⟩)
  have h := Submodule.topologicalClosure_minimal _ hle (hc.preimage T.continuous)
  rw [hv] at h
  exact h (Submodule.mem_top : x ∈ (⊤ : Submodule ℂ (E i)))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (p : ∀ i, A i → F i → H)
  (hg : ∀ i (a b : A i) (x y : F i),
    inner ℂ (p i a x) (p i b y) = inner ℂ (v i a) (v i b) * inner ℂ x y)
  (ho : ∀ i j, i ≠ j → ∀ (a : A i) (x : F i) (b : A j) (y : F j),
    inner ℂ (p i a x) (p j b y) = 0)

include hg ho in
theorem singleGeneratorTensor_gram (a b : Σ i, A i × F i) :
    inner ℂ (singleGeneratorTensor F v a) (singleGeneratorTensor F v b) =
      inner ℂ (p a.1 a.2.1 a.2.2) (p b.1 b.2.1 b.2.2) := by
  rcases a with ⟨i,x,y⟩
  rcases b with ⟨j,x',y'⟩
  by_cases h : i = j
  · subst j
    simp only [singleGeneratorTensor, lp.inner_single_left, lp.single_apply_self,
      HilbertTensor.pure_inner, hg]
  · simp only [singleGeneratorTensor, lp.inner_single_left, lp.single_apply_ne _ _ _ h,
      inner_zero_right, ho i j h]

variable [CompleteSpace H]
  (hd : (Submodule.span ℂ (Set.range (fun d : Σ i, A i × F i =>
    p d.1 d.2.1 d.2.2))).topologicalClosure = ⊤)

def orthogonalGeneratorPairs :
    lp (fun i => HilbertTensor (E i) (F i)) 2 ≃ₗᵢ[ℂ] H :=
  LinearIsometryEquiv.ofSurjective
    (kernelRealizationIsometry (singleGeneratorTensor F v)
      (fun d : Σ i, A i × F i => p d.1 d.2.1 d.2.2)
      (singleGeneratorTensor_dense F v hv) (singleGeneratorTensor_gram F v p hg ho))
    (kernelRealizationIsometry_surjective _ _ (singleGeneratorTensor_dense F v hv) hd _)

@[simp] theorem orthogonalGeneratorPairs_pure (i : ι) (a : A i) (y : F i) :
    orthogonalGeneratorPairs F v hv p hg ho hd
      (lp.single 2 i (HilbertTensor.pure (v i a) y)) = p i a y :=
  kernelRealizationIsometry_apply (singleGeneratorTensor F v)
    (fun d : Σ i, A i × F i => p d.1 d.2.1 d.2.2)
    (singleGeneratorTensor_dense F v hv) (singleGeneratorTensor_gram F v p hg ho) ⟨i,a,y⟩

end Generators

variable {ι : Type*} (E : ι → Type*) (F : ι → Type*) (thirdFactor : ι → Type*)
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℂ (F i)]
  [∀ i, NormedAddCommGroup (thirdFactor i)] [∀ i, InnerProductSpace ℂ (thirdFactor i)]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (p : ∀ i, E i → F i → thirdFactor i → H)
  (hg : ∀ i (x x' : E i) (y y' : F i) (z z' : thirdFactor i),
    inner ℂ (p i x y z) (p i x' y' z') = inner ℂ x x' * inner ℂ y y' * inner ℂ z z')
  (ho : ∀ i j, i ≠ j → ∀ (x : E i) (y : F i) (z : thirdFactor i) (x' : E j) (y' : F j) (z' : thirdFactor j),
    inner ℂ (p i x y z) (p j x' y' z') = 0)
  (hd : (Submodule.span ℂ (Set.range (fun d : Σ i, (E i × F i) × thirdFactor i =>
    p d.1 d.2.1.1 d.2.1.2 d.2.2))).topologicalClosure = ⊤)

def hilbertTensorPair (i : ι) (a : E i × F i) := HilbertTensor.pure a.1 a.2

theorem hilbertTensorPair_dense (i : ι) :
    (Submodule.span ℂ (Set.range (hilbertTensorPair E F i))).topologicalClosure = ⊤ := by
  unfold hilbertTensorPair
  rw [HilbertTensor.pure_range]
  exact HilbertTensor.pure_dense

include hg in
omit [CompleteSpace H] in
theorem hilbertTensorPair_gram (i : ι) (a b : E i × F i) (x y : thirdFactor i) :
    inner ℂ (p i a.1 a.2 x) (p i b.1 b.2 y) =
      inner ℂ (hilbertTensorPair E F i a) (hilbertTensorPair E F i b) * inner ℂ x y := by
  rw [hilbertTensorPair, hilbertTensorPair, HilbertTensor.pure_inner, hg]

def orthogonalHilbertTriples :
    lp (fun i => HilbertTensor (HilbertTensor (E i) (F i)) (thirdFactor i)) 2 ≃ₗᵢ[ℂ] H :=
  orthogonalGeneratorPairs thirdFactor (hilbertTensorPair E F) (hilbertTensorPair_dense E F)
    (fun i a => p i a.1 a.2) (hilbertTensorPair_gram E F thirdFactor p hg)
    (fun i j h a x b y => ho i j h a.1 a.2 x b.1 b.2 y) hd

@[simp] theorem orthogonalHilbertTriples_pure (i : ι) (x : E i) (y : F i) (z : thirdFactor i) :
    orthogonalHilbertTriples E F thirdFactor p hg ho hd
      (lp.single 2 i (HilbertTensor.pure (HilbertTensor.pure x y) z)) = p i x y z :=
  orthogonalGeneratorPairs_pure thirdFactor (hilbertTensorPair E F) (hilbertTensorPair_dense E F)
    (fun i a => p i a.1 a.2) (hilbertTensorPair_gram E F thirdFactor p hg)
    (fun i j h a x b y => ho i j h a.1 a.2 x b.1 b.2 y) hd i (x,y) z

end Wormholes
