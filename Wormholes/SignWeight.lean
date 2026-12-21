module

public import Wormholes.SignOrder

/-!
# The product of weights on an ordered finite carrier

The enumeration supplies finiteness without requiring a chosen `Fintype`
instance on the carrier. The product is independent of the enumeration.
-/

@[expose] public noncomputable section

namespace Wormholes.SignModel.Order

variable {α β : Type*}

/-- The product of all signed weights, using the supplied finite order. -/
def weight (a : Order α) (v : α → ℤˣ) : ℤˣ :=
  ∏ i : Fin a.pointCount, v (a.enum.symm i)

/-- An available `Fintype` instance computes the same product. -/
theorem weight_eq_prod (a : Order α) [Fintype α] (v : α → ℤˣ) :
    a.weight v = ∏ x, v x := by
  exact a.enum.symm.prod_comp v

@[simp]
theorem weight_one (a : Order α) : a.weight (fun _ => 1) = 1 := by
  simp [weight]

@[simp]
theorem weight_const (a : Order α) (c : ℤˣ) :
    a.weight (fun _ => c) = c ^ a.pointCount := by
  simp [weight]

theorem weight_mul (a : Order α) (v w : α → ℤˣ) :
    a.weight (fun x => v x * w x) = a.weight v * a.weight w := by
  simp only [weight, Finset.prod_mul_distrib]

/-- Equivalences preserve the full product, for any enumerations. -/
theorem weight_reindex (a : Order α) (b : Order β) (e : α ≃ β) (v : β → ℤˣ) :
    a.weight (fun x => v (e x)) = b.weight v := by
  let : Fintype α := Fintype.ofEquiv (Fin a.pointCount) a.enum.symm
  let : Fintype β := Fintype.ofEquiv (Fin b.pointCount) b.enum.symm
  rw [weight_eq_prod, weight_eq_prod]
  exact e.prod_comp v

/-- Summing carriers multiplies their products of weights. -/
theorem weight_sum (a : Order α) (b : Order β) (v : α → ℤˣ) (w : β → ℤˣ) :
    (a.sum b).weight (Sum.elim v w) = a.weight v * b.weight w := by
  let : Fintype α := Fintype.ofEquiv (Fin a.pointCount) a.enum.symm
  let : Fintype β := Fintype.ofEquiv (Fin b.pointCount) b.enum.symm
  simp only [weight_eq_prod, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]

end Wormholes.SignModel.Order
