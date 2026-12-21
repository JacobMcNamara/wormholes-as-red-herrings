module

public import Wormholes.CyclicPinGroup

/-!
# The diagonal quotient square relation

In the central quotient of `H ⋊ μ₄` by `(c,2)`, the original group embeds,
the lift of the cyclic generator squares to the image of `c`, and its
conjugation action is the specified action of `-1`.

These are generic algebraic identities, without a geometric identification.
-/

@[expose] public noncomputable section

namespace Wormholes.CyclicPinExtension.Data

variable {H : Type*} [Group H] (D : Data H)

/-- Impose the central diagonal relation `(c,2)=1`. -/
abbrev Quotient := D.Extension ⧸ D.diagonal

/-- The canonical inclusion of the original group into the quotient. -/
def inclusion : H →* D.Quotient :=
  (QuotientGroup.mk' D.diagonal).comp SemidirectProduct.inl

/-- The class of the element `(1,1)` of `H ⋊ μ₄`. -/
def lift : D.Quotient :=
  QuotientGroup.mk' D.diagonal (SemidirectProduct.inr zeta)

theorem inclusion_injective : Function.Injective D.inclusion := by
  apply (injective_iff_map_eq_one D.inclusion).mpr
  intro x hx
  have hm : (SemidirectProduct.inl x : D.Extension) ∈ D.diagonal :=
    (QuotientGroup.eq_one_iff _).mp hx
  rcases hm with ho | hd
  · exact congrArg SemidirectProduct.left ho
  · exact False.elim (zeta_sq_ne_one (congrArg SemidirectProduct.right hd).symm)

theorem diagonalElement_class :
    QuotientGroup.mk' D.diagonal D.diagonalElement = 1 :=
  (QuotientGroup.eq_one_iff _).mpr (Or.inr rfl)

/-- The square of the lifted odd generator is the central element. -/
theorem lift_sq : D.lift ^ 2 = D.inclusion D.centralElement := by
  have hd : D.inclusion D.centralElement * D.lift ^ 2 = 1 := by
    change QuotientGroup.mk' D.diagonal (SemidirectProduct.inl D.centralElement) *
      (QuotientGroup.mk' D.diagonal (SemidirectProduct.inr zeta)) ^ 2 = 1
    rw [← map_pow, ← map_mul]
    have he : (SemidirectProduct.inl D.centralElement : D.Extension) *
        (SemidirectProduct.inr zeta) ^ 2 = D.diagonalElement := by
      rw [← map_pow]
      exact (SemidirectProduct.mk_eq_inl_mul_inr (zeta ^ 2) D.centralElement).symm
    rw [he]
    exact D.diagonalElement_class
  apply mul_left_cancel (a := D.inclusion D.centralElement)
  rw [hd, ← map_mul, ← pow_two, D.square, map_one]

/-- Conjugation by the lifted odd generator acts by the prescribed sign action. -/
theorem lift_conjugate (x : H) :
    D.lift * D.inclusion x * D.lift⁻¹ = D.inclusion (D.action (-1) x) := by
  let q := QuotientGroup.mk' D.diagonal
  calc
    D.lift * D.inclusion x * D.lift⁻¹ =
        q (SemidirectProduct.inr zeta * SemidirectProduct.inl x *
          SemidirectProduct.inr zeta⁻¹) := by
      simp only [map_mul, map_inv]
      rfl
    _ = q (SemidirectProduct.inl (D.cyclicAction zeta x)) :=
      congrArg q (SemidirectProduct.inl_aut zeta x).symm
    _ = D.inclusion (D.action (-1) x) := by rw [cyclicAction_zeta]; rfl

theorem lift_four : D.lift ^ 4 = 1 := by
  change D.lift ^ (2 * 2) = 1
  rw [pow_mul, D.lift_sq, ← map_pow, D.square, map_one]

/-- The lifted generator squares to the identity exactly when `c` is trivial. -/
theorem lift_sq_eq_one_iff : D.lift ^ 2 = 1 ↔ D.centralElement = 1 := by
  rw [D.lift_sq, ← D.inclusion.map_one, D.inclusion_injective.eq_iff]

end Wormholes.CyclicPinExtension.Data
