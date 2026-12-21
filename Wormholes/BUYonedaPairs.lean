module

public import Wormholes.OrthogonalHilbertPairs
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.Completion
public import HilbertSum.Operator

/-!
# Operators on orthogonal sums of completed tensor products

Uniformly bounded pairs of maps act on each tensor summand. In
particular the resulting operators are determined by their action on
single pure tensors.
-/

@[expose] public noncomputable section

open scoped Classical

namespace Wormholes

variable {I : Type*} {E F E' F' : I → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℂ (F i)]
  [∀ i, NormedAddCommGroup (E' i)] [∀ i, InnerProductSpace ℂ (E' i)]
  [∀ i, NormedAddCommGroup (F' i)] [∀ i, InnerProductSpace ℂ (F' i)]

theorem singlePureTensor_ext_clm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f g : lp (fun i => HilbertTensor (E i) (F i)) 2 →L[ℂ] G}
    (h : ∀ i (x : E i) (y : F i), f (lp.single 2 i (HilbertTensor.pure x y)) =
      g (lp.single 2 i (HilbertTensor.pure x y))) : f = g := by
  apply ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr (singlePureTensor_dense E F))
  rintro _ ⟨⟨i,x,y⟩,rfl⟩
  exact h i x y

theorem singlePureTensor_range {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    [CompleteSpace G] (U : G →ₗᵢ[ℂ] lp (fun i => HilbertTensor (E i) (F i)) 2)
    (h : ∀ i (x : E i) (y : F i), ∃ z, U z = lp.single 2 i (HilbertTensor.pure x y)) :
    Function.Surjective U := by
  suffices ht : ⊤ ≤ U.toLinearMap.range from fun y => ht (Submodule.mem_top : y ∈ _)
  rw [← singlePureTensor_dense E F]
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    U.isometry.isClosedEmbedding.isClosed_range
  rintro _ ⟨⟨i,x,y⟩,rfl⟩
  exact h i x y

open TensorProduct (mapLCompletion norm_mapLCompletion_le mapLCompletion_tmul
  adjoint_mapLCompletion)
open HilbertSum (lpMap lpMap_norm_le lpMap_single lpMap_adjoint)

variable (f : ∀ i, E i →L[ℂ] E' i) (g : ∀ i, F i →L[ℂ] F' i) {M : ℝ}
  (h : ∀ i, ‖f i‖ * ‖g i‖ ≤ M)

def tensorFamilyMap : lp (fun i => HilbertTensor (E i) (F i)) 2 →L[ℂ]
    lp (fun i => HilbertTensor (E' i) (F' i)) 2 :=
  lpMap (fun i => mapLCompletion (f i) (g i))
    ⟨M, fun i => (norm_mapLCompletion_le _ _).trans (h i)⟩

theorem norm_tensorFamilyMap_le (hm : 0 ≤ M) : ‖tensorFamilyMap f g h‖ ≤ M :=
  lpMap_norm_le _ _ hm (fun i => (norm_mapLCompletion_le _ _).trans (h i))

theorem tensorFamilyMap_pure (i : I) (x : E i) (y : F i) :
    tensorFamilyMap f g h (lp.single 2 i (HilbertTensor.pure x y)) =
      lp.single 2 i (HilbertTensor.pure (f i x) (g i y)) := by
  rw [tensorFamilyMap, lpMap_single]
  exact congrArg (lp.single 2 i) (mapLCompletion_tmul (f i) (g i) x y)

variable [∀ i, CompleteSpace (E i)] [∀ i, CompleteSpace (F i)]
  [∀ i, CompleteSpace (E' i)] [∀ i, CompleteSpace (F' i)]

theorem tensorFamilyMap_adjoint {f' : ∀ i, E' i →L[ℂ] E i} {g' : ∀ i, F' i →L[ℂ] F i}
    {N : ℝ} (h' : ∀ i, ‖f' i‖ * ‖g' i‖ ≤ N)
    (hf : ∀ i, f' i = (f i).adjoint) (hg : ∀ i, g' i = (g i).adjoint) :
    tensorFamilyMap f' g' h' = (tensorFamilyMap f g h).adjoint := by
  unfold tensorFamilyMap
  rw [lpMap_adjoint]
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext i
  rw [HilbertSum.lpMap_apply, HilbertSum.lpMap_apply, adjoint_mapLCompletion, hf, hg]

end Wormholes
