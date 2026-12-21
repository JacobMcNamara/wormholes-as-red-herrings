module
public import Wormholes.MinimalRealization
public import Wormholes.TensorRepresentation

/-!
# A Hilbert space permutation used for contracting two cups

The map below exchanges two copies of the same Hilbert space, leaving a
third factor untouched. This is an auxiliary ordinary Hilbert space map.
The geometric super symmetry is a separate operation.
-/
@[expose] public noncomputable section
namespace Wormholes

variable {H K E W : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  (p : H →L[ℂ] K →L[ℂ] E) (q : H →L[ℂ] E →L[ℂ] W)
  (hp : (Submodule.span ℂ {p a b | (a : H) (b : K)}).topologicalClosure = ⊤)
  (hq : (Submodule.span ℂ {q a b | (a : H) (b : E)}).topologicalClosure = ⊤)

def triple (i : H × H × K) := q i.1 (p i.2.1 i.2.2)

include hp hq in
theorem triple_dense :
    (Submodule.span ℂ (Set.range (triple p q))).topologicalClosure = ⊤ := by
  let M := (Submodule.span ℂ (Set.range (triple p q))).topologicalClosure
  have hc : IsClosed (M : Set W) := Submodule.isClosed_topologicalClosure _
  apply top_unique
  change ⊤ ≤ M
  rw [← hq]
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hc
  rintro _ ⟨x, v, rfl⟩
  have ht : (⊤ : Submodule ℂ E) ≤ M.comap (q x).toLinearMap := by
    rw [← hp]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (hc.preimage (q x).continuous)
    rintro _ ⟨y, z, rfl⟩
    exact (Submodule.span ℂ (Set.range (triple p q))).le_topologicalClosure
      (Submodule.subset_span ⟨(x, y, z), rfl⟩)
  exact ht (Submodule.mem_top : v ∈ (⊤ : Submodule ℂ E))

variable [CompleteSpace W]
  (ip : ∀ x y a b, inner ℂ (p x a) (p y b) = inner ℂ x y * inner ℂ a b)
  (iq : ∀ x y a b, inner ℂ (q x a) (q y b) = inner ℂ x y * inner ℂ a b)

include hp hq ip iq in
theorem exists_tripleSwap :
    ∃ T : W →L[ℂ] W, ∀ x y z, T (q x (p y z)) = q y (p x z) := by
  let v : H × H × K → W := fun i => q i.2.1 (p i.1 i.2.2)
  have hg : ∀ i j, inner ℂ (triple p q i) (triple p q j) = inner ℂ (v i) (v j) := by
    intro i j
    simp only [v, triple, iq, ip]
    ring
  refine ⟨(kernelRealizationIsometry _ _ (triple_dense p q hp hq) hg).toContinuousLinearMap,
    fun x y z => ?_⟩
  exact kernelRealizationIsometry_apply _ _ (triple_dense p q hp hq) hg (x, y, z)

end Wormholes
