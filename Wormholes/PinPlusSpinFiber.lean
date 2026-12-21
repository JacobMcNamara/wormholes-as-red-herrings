module

public import Wormholes.PinPlusKernel

/-!
# Fibers of the spin action on vectors

Two spin lifts inducing the same action on vectors differ by the
central sign. Their quotient is even, so commutation with vectors puts
it in the twisted center of the Clifford algebra.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPlus

open CliffordAlgebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem spin_reverse_mul (x : spinGroup (form V)) :
    reverse x.val * x.val = 1 := by
  have he := spinGroup.star_mul_self_of_mem x.property
  rwa [CliffordAlgebra.star_def, spinGroup.involute_eq x.property] at he

theorem spin_fiber [FiniteDimensional ℝ V] (x y : spinGroup (form V))
    (h : ∀ v : V, x.val * ι (form V) v * reverse x.val = y.val * ι (form V) v * reverse y.val) :
    x.val = y.val ∨ x.val = -y.val := by
  let z := y⁻¹ * x
  have hz : z.val = reverse y.val * x.val := by
    change star y.val * x.val = _
    rw [CliffordAlgebra.star_def, spinGroup.involute_eq y.property]
  have hc (v : V) : involute z.val * ι (form V) v = ι (form V) v * z.val := by
    rw [spinGroup.involute_eq z.property, hz]
    have he := congrArg (fun a => reverse y.val * a * x.val) (h v)
    rw [← mul_assoc, ← mul_assoc, mul_assoc _ (reverse x.val), spin_reverse_mul, mul_one,
      ← mul_assoc (reverse y.val), ← mul_assoc (reverse y.val), spin_reverse_mul, one_mul,
      mul_assoc _ (reverse y.val)] at he
    exact he
  obtain ⟨r, hr⟩ := Support.twisted_center z.val hc
  have hsq : r * r = 1 := by
    apply (algebraMap ℝ (CliffordAlgebra (form V))).injective
    have he := spin_reverse_mul z
    rw [← hr, reverse.commutes] at he
    rwa [map_mul, map_one]
  have hy : y.val * z.val = x.val := congrArg Subtype.val (mul_inv_cancel_left y x)
  rw [← hr] at hy
  rcases mul_self_eq_one_iff.mp hsq with h1 | h1
  · left
    rwa [h1, map_one, mul_one, eq_comm] at hy
  · right
    rwa [h1, map_neg, map_one, mul_neg_one, eq_comm] at hy

end Wormholes.PinPlus
