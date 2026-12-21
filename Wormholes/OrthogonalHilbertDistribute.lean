module

public import Wormholes.OrthogonalHilbertTriples

/-!
# Tensoring a Hilbert sum with a spectator factor

In each summand, distribute a unitary decomposition of the first
factor over a tensor product. The map on generators determines the
unitary, for arbitrary labels and with different spectator spaces.
-/

@[expose] public noncomputable section

open scoped Classical

namespace Wormholes

/-- The inclusion of a summand is independent of the equality decision
used for the zero coordinates. This matters at product index types. -/
theorem single_independent {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    {d e : DecidableEq ι} {i : ι} {x : E i} :
    @lp.single ι E _ d 2 i x = @lp.single ι E _ e 2 i x := by
  cases Subsingleton.elim d e
  rfl

variable {ι κ : Type*} (E : ι → κ → Type*) (F : ι → Type*) {targetSpaces : ι → Type*}
  [∀ i j, NormedAddCommGroup (E i j)] [∀ i j, InnerProductSpace ℂ (E i j)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℂ (F i)]
  [∀ i, NormedAddCommGroup (targetSpaces i)] [∀ i, InnerProductSpace ℂ (targetSpaces i)]
  (T : ∀ i, lp (E i) 2 ≃ₗᵢ[ℂ] targetSpaces i)

def distributeTensorGenerator (a : ι × κ) (x : E a.1 a.2) (y : F a.1) :
    lp (fun i => HilbertTensor (targetSpaces i) (F i)) 2 :=
  lp.single 2 a.1 (HilbertTensor.pure (T a.1 (lp.single 2 a.2 x)) y)

theorem distributeTensorGenerator_inner (a : ι × κ) (x u : E a.1 a.2) (y v : F a.1) :
    inner ℂ (distributeTensorGenerator E F T a x y)
      (distributeTensorGenerator E F T a u v) = inner ℂ x u * inner ℂ y v := by
  rw [distributeTensorGenerator, distributeTensorGenerator, lp.inner_single_left,
    lp.single_apply_self, HilbertTensor.pure_inner, LinearIsometryEquiv.inner_map_map,
    lp.inner_single_left, lp.single_apply_self]

theorem distributeTensorGenerator_orthogonal (a b : ι × κ) (h : a ≠ b)
    (x : E a.1 a.2) (y : F a.1) (u : E b.1 b.2) (v : F b.1) :
    inner ℂ (distributeTensorGenerator E F T a x y)
      (distributeTensorGenerator E F T b u v) = 0 := by
  rcases a with ⟨i,j⟩
  rcases b with ⟨k,l⟩
  by_cases hi : i = k
  · subst k
    have hj : j ≠ l := fun e => h (Prod.ext rfl e)
    simp only [distributeTensorGenerator, lp.inner_single_left, lp.single_apply_self,
      HilbertTensor.pure_inner, LinearIsometryEquiv.inner_map_map,
      lp.single_apply_ne _ _ _ hj, inner_zero_right, zero_mul]
  · simp only [distributeTensorGenerator, lp.inner_single_left,
      lp.single_apply_ne _ _ _ hi, inner_zero_right]

theorem distributeTensorGenerator_dense :
    (Submodule.span ℂ (Set.range (fun d : Σ a : ι × κ, E a.1 a.2 × F a.1 =>
      distributeTensorGenerator E F T d.1 d.2.1 d.2.2))).topologicalClosure = ⊤ := by
  let M := (Submodule.span ℂ (Set.range (fun d : Σ a : ι × κ, E a.1 a.2 × F a.1 =>
    distributeTensorGenerator E F T d.1 d.2.1 d.2.2))).topologicalClosure
  have hc : IsClosed (M : Set (lp (fun i => HilbertTensor (targetSpaces i) (F i)) 2)) :=
    Submodule.isClosed_topologicalClosure _
  apply top_unique
  rw [← singlePureTensor_dense targetSpaces F]
  apply Submodule.topologicalClosure_minimal _ _ hc
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i,x,y⟩,rfl⟩
  obtain ⟨u,rfl⟩ := (T i).surjective x
  let L := (singleTensorLeft F targetSpaces i y).comp (T i).toContinuousLinearEquiv.toContinuousLinearMap
  apply hc.mem_of_tendsto (L.hasSum (lp.hasSum_single ENNReal.ofNat_ne_top u))
  refine Filter.Eventually.of_forall fun s => M.sum_mem fun j _ => ?_
  exact Submodule.le_topologicalClosure _
    (Submodule.subset_span ⟨⟨(i,j),u j,y⟩,rfl⟩)

def distributeHilbertTensor :
    lp (fun a : ι × κ => HilbertTensor (E a.1 a.2) (F a.1)) 2 ≃ₗᵢ[ℂ]
      lp (fun i => HilbertTensor (targetSpaces i) (F i)) 2 :=
  orthogonalHilbertPairs (fun a : ι × κ => E a.1 a.2) (fun a => F a.1)
    (distributeTensorGenerator E F T) (distributeTensorGenerator_inner E F T)
    (distributeTensorGenerator_orthogonal E F T) (distributeTensorGenerator_dense E F T)

@[simp] theorem distributeHilbertTensor_pure (i : ι) (j : κ) (x : E i j) (y : F i) :
    distributeHilbertTensor E F T (lp.single 2 (i,j) (HilbertTensor.pure x y)) =
      lp.single 2 i (HilbertTensor.pure (T i (lp.single 2 j x)) y) := by
  refine Eq.trans (congrArg (distributeHilbertTensor E F T) ?_)
    (orthogonalHilbertPairs_pure (fun a : ι × κ => E a.1 a.2) (fun a => F a.1)
    (distributeTensorGenerator E F T) (distributeTensorGenerator_inner E F T)
    (distributeTensorGenerator_orthogonal E F T) (distributeTensorGenerator_dense E F T)
    (i,j) x y)
  exact single_independent

end Wormholes
