module

public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Coordinatewise antiunitaries of Hilbert sums

The direct sum of conjugate-linear isometric equivalences acts on the full
square-summable family. Equality of coordinate norms gives both summability
and preservation of the sum norm, for an arbitrary index type.
-/

@[expose] public noncomputable section

namespace HilbertSum

variable {ι : Type*} {E : ι → Type*} {F : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℂ (F i)]
  (e : ∀ i, E i ≃ₗᵢ⋆[ℂ] F i)

/-- Take the Hilbert sum of a family of antiunitaries. -/
def lpAntiunitary : lp E 2 ≃ₗᵢ⋆[ℂ] lp F 2 where
  toFun x := ⟨fun i => e i (x i),
    (lp.memℓp x).mono' (fun i => ((e i).norm_map (x i)).le)⟩
  invFun y := ⟨fun i => (e i).symm (y i),
    (lp.memℓp y).mono' (fun i => ((e i).symm.norm_map (y i)).le)⟩
  left_inv x := lp.ext (funext fun i => (e i).symm_apply_apply (x i))
  right_inv y := lp.ext (funext fun i => (e i).apply_symm_apply (y i))
  map_add' x y := lp.ext (funext fun i => (e i).map_add (x i) (y i))
  map_smul' c x := lp.ext (funext fun i => map_smulₛₗ (e i) c (x i))
  norm_map' x := by
    rw [← lp.norm_toNorm, ← lp.norm_toNorm (x := x)]
    exact congrArg norm (lp.ext (funext fun i => (e i).norm_map (x i)))

@[simp] theorem lpAntiunitary_apply (x : lp E 2) (i : ι) :
    lpAntiunitary e x i = e i (x i) := rfl

@[simp] theorem lpAntiunitary_symm_apply (y : lp F 2) (i : ι) :
    (lpAntiunitary e).symm y i = (e i).symm (y i) := rfl

@[simp] theorem lpAntiunitary_single [DecidableEq ι] (i : ι) (x : E i) :
    lpAntiunitary e (lp.single 2 i x) = lp.single 2 i (e i x) := by
  apply lp.ext
  funext j
  by_cases h : j = i
  · subst j
    simp only [lpAntiunitary_apply, lp.single_apply_self]
  · simp only [lpAntiunitary_apply, lp.single_apply_ne _ _ _ h, map_zero]

@[simp] theorem lpAntiunitary_symm_single [DecidableEq ι] (i : ι) (y : F i) :
    (lpAntiunitary e).symm (lp.single 2 i y) = lp.single 2 i ((e i).symm y) := by
  apply (lpAntiunitary e).injective
  rw [LinearIsometryEquiv.apply_symm_apply, lpAntiunitary_single,
    LinearIsometryEquiv.apply_symm_apply]

end HilbertSum
