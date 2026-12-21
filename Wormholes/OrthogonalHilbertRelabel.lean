module

public import Wormholes.OrthogonalHilbertPairs

/-!
# Changing the incoming Hilbert factors of an orthogonal sum

The unitary carries a pure tensor in the indicated sector to its image
under the chosen unitary on the second leg. No choice of bases is needed.
-/

@[expose] public noncomputable section

namespace Wormholes

open scoped Classical

variable {ι : Type*} (E : ι → Type*) {F : ι → Type*} {targetSpaces : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℂ (F i)]
  [∀ i, NormedAddCommGroup (targetSpaces i)] [∀ i, InnerProductSpace ℂ (targetSpaces i)]
  (e : ∀ i, F i ≃ₗᵢ[ℂ] targetSpaces i)

theorem relabelSecond_inner (i : ι) (x x' : E i) (y y' : F i) :
    inner ℂ (lp.single (E := fun j => HilbertTensor (E j) (targetSpaces j)) 2 i (HilbertTensor.pure x (e i y)))
      (lp.single 2 i (HilbertTensor.pure x' (e i y'))) = inner ℂ x x' * inner ℂ y y' := by
  rw [lp.inner_single_left, lp.single_apply_self, HilbertTensor.pure_inner,
    LinearIsometryEquiv.inner_map_map]

theorem relabelSecond_orthogonal (i j : ι) (h : i ≠ j)
    (x : E i) (y : F i) (x' : E j) (y' : F j) :
    inner ℂ (lp.single (E := fun k => HilbertTensor (E k) (targetSpaces k)) 2 i (HilbertTensor.pure x (e i y)))
      (lp.single 2 j (HilbertTensor.pure x' (e j y'))) = 0 := by
  rw [lp.inner_single_left, lp.single_apply_ne _ _ _ h, inner_zero_right]

theorem relabelSecond_dense :
    (Submodule.span ℂ (Set.range (fun d : Σ i, E i × F i =>
      lp.single (E := fun k => HilbertTensor (E k) (targetSpaces k)) 2 d.1
        (HilbertTensor.pure d.2.1 (e d.1 d.2.2))))).topologicalClosure = ⊤ := by
  rw [← top_le_iff, ← singlePureTensor_dense E targetSpaces]
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_mono
  rintro _ ⟨⟨i, x, y⟩, rfl⟩
  obtain ⟨z, rfl⟩ := (e i).surjective y
  exact ⟨⟨i, x, z⟩, rfl⟩

def relabelSecond :
    lp (fun i => HilbertTensor (E i) (F i)) 2 ≃ₗᵢ[ℂ]
      lp (fun i => HilbertTensor (E i) (targetSpaces i)) 2 :=
  orthogonalHilbertPairs E F (fun i x y => lp.single 2 i (HilbertTensor.pure x (e i y)))
    (relabelSecond_inner E e) (relabelSecond_orthogonal E e) (relabelSecond_dense E e)

@[simp] theorem relabelSecond_pure (i : ι) (x : E i) (y : F i) :
    relabelSecond E e (lp.single 2 i (HilbertTensor.pure x y)) =
      lp.single 2 i (HilbertTensor.pure x (e i y)) :=
  orthogonalHilbertPairs_pure E F
    (fun j a b => lp.single 2 j (HilbertTensor.pure a (e j b)))
    (relabelSecond_inner E e) (relabelSecond_orthogonal E e) (relabelSecond_dense E e) i x y

theorem singlePureTensor_ext {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {U V : lp (fun i => HilbertTensor (E i) (F i)) 2 ≃ₗᵢ[ℂ] H}
    (h : ∀ i (x : E i) (y : F i), U (lp.single 2 i (HilbertTensor.pure x y)) =
      V (lp.single 2 i (HilbertTensor.pure x y))) : U = V := by
  have he : U.toLinearIsometry.toContinuousLinearMap =
      V.toLinearIsometry.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr (singlePureTensor_dense E F))
    rintro _ ⟨⟨i, x, y⟩, rfl⟩
    exact h i x y
  ext x
  exact DFunLike.congr_fun he x

end Wormholes
