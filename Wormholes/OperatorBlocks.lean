module

public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.lpSpace

/-!
# Uniform norm bounds from jointly faithful operator blocks

The bounded product of the blocks is taken as a nonunital C*-algebra.
This permits zero-dimensional Hilbert spaces and empty index types.
-/

@[expose] public noncomputable section

open scoped ENNReal

namespace Wormholes.TracePairingData

variable {A ι : Type*} [CStarAlgebra A] {H : ι → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
  [∀ i, CompleteSpace (H i)]
  (ρ : ∀ i, A →⋆ₙₐ[ℂ] (H i →L[ℂ] H i))

/-- The product representation is well defined by contractivity of every block. -/
def blockRepresentation : A →⋆ₙₐ[ℂ] lp (fun i => H i →L[ℂ] H i) ∞ where
  toFun a := ⟨fun i => ρ i a, memℓp_infty ⟨‖a‖, by
    rintro _ ⟨i, rfl⟩
    exact NonUnitalStarAlgHom.norm_apply_le (ρ i) a⟩⟩
  map_zero' := lp.ext (funext fun i => map_zero (ρ i))
  map_add' a b := lp.ext (funext fun i => map_add (ρ i) a b)
  map_mul' a b := lp.ext (funext fun i => map_mul (ρ i) a b)
  map_smul' c a := lp.ext (funext fun i => map_smul (ρ i) c a)
  map_star' a := lp.ext (funext fun i => map_star (ρ i) a)

@[simp] theorem blockRepresentation_apply (a : A) (i : ι) :
    blockRepresentation ρ a i = ρ i a := rfl

/-- Joint faithfulness makes the product representation isometric. -/
theorem blockRepresentation_norm (hρ : ∀ a b : A, (∀ i, ρ i a = ρ i b) → a = b)
    (a : A) : ‖blockRepresentation ρ a‖ = ‖a‖ := by
  apply NonUnitalStarAlgHom.norm_map
  intro x y hxy
  apply hρ
  intro i
  exact congrArg (fun f : lp (fun j => H j →L[ℂ] H j) ∞ => f i) hxy

/-- A common nonnegative bound on the jointly faithful blocks bounds the
original C*-algebra norm. -/
theorem norm_le_of_faithful_blocks (hρ : ∀ a b : A, (∀ i, ρ i a = ρ i b) → a = b)
    (a : A) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ i, ‖ρ i a‖ ≤ M) : ‖a‖ ≤ M := by
  rw [← blockRepresentation_norm ρ hρ a]
  exact lp.norm_le_of_forall_le hM hb

end Wormholes.TracePairingData
