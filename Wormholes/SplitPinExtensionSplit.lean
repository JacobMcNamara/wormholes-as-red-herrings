module

public import Wormholes.SplitPinExtensionBase
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# The split extension by reversal

The sign group acts on the normal subgroup by the involution `alpha`.
The resulting semidirect product has a reversal of order two, while the
included normal generator retains its original square.
-/

@[expose] public noncomputable section

namespace Wormholes.SplitPinExtension

/-- The nontrivial sign acts by the involution `alpha`. -/
def action : ℤˣ →* MulAut AxisStabilizer where
  toFun s := if s = 1 then 1 else alpha
  map_one' := by simp
  map_mul' s t := by
    have hn : (-1 : ℤˣ) ≠ 1 := by decide
    rcases Int.units_eq_one_or s with rfl | rfl <;>
      rcases Int.units_eq_one_or t with rfl | rfl <;>
      simp [hn, alpha_sq]

@[simp] theorem action_one : action 1 = 1 := action.map_one

@[simp] theorem action_neg_one : action (-1) = alpha := by
  simp [action, show (-1 : ℤˣ) ≠ 1 by decide]

/-- The split extension of the normal subgroup by the sign group. -/
abbrev Split := AxisStabilizer ⋊[action] ℤˣ

/-- Inclusion of the normal subgroup in the split extension. -/
def incl : AxisStabilizer →* Split := SemidirectProduct.inl

/-- The canonical order-two reversal in the split extension. -/
def reversal : Split := SemidirectProduct.inr (-1)

theorem incl_injective : Function.Injective incl := SemidirectProduct.inl_injective

@[simp] theorem reversal_sq : reversal * reversal = 1 := by
  unfold reversal
  rw [← map_mul, Int.units_mul_self, map_one]

@[simp] theorem reversal_pow_two : reversal ^ 2 = 1 := by
  simpa only [pow_two] using reversal_sq

theorem reversal_ne_one : reversal ≠ 1 := by
  intro he
  have hr := congrArg SemidirectProduct.right he
  change (-1 : ℤˣ) = 1 at hr
  exact (show (-1 : ℤˣ) ≠ 1 by decide) hr

@[simp] theorem reversal_inv : reversal⁻¹ = reversal :=
  (eq_inv_of_mul_eq_one_left reversal_sq).symm

theorem reversal_conj (h : AxisStabilizer) :
    reversal * incl h * reversal⁻¹ = incl (alpha h) := by
  simpa only [reversal, incl, map_inv, action_neg_one] using
    (SemidirectProduct.inl_aut (φ := action) (-1) h).symm

/-- Combining reversal with the normal generator still squares to one. -/
@[simp] theorem reversal_normal_sq : (reversal * incl normal) ^ 2 = 1 := by
  apply SemidirectProduct.ext <;>
    simp [pow_two, reversal, incl, action_neg_one, alpha_eq_inv]

/-- Inclusion preserves the nontrivial square of the normal generator. -/
theorem incl_normal_sq : incl normal * incl normal = incl deckH := by
  rw [← map_mul, normal_sq]

theorem incl_normal_pow_two : incl normal ^ 2 = incl deckH := by
  simpa only [pow_two] using incl_normal_sq

/-- Projection onto the sign quotient. -/
def projection : Split →* ℤˣ := SemidirectProduct.rightHom

@[simp] theorem projection_incl (h : AxisStabilizer) : projection (incl h) = 1 := rfl

@[simp] theorem projection_reversal : projection reversal = -1 := rfl

theorem projection_surjective : Function.Surjective projection :=
  SemidirectProduct.rightHom_surjective

theorem range_incl_eq_ker_projection : incl.range = projection.ker :=
  SemidirectProduct.range_inl_eq_ker_rightHom

end Wormholes.SplitPinExtension
