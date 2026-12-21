module

public import Wormholes.IntervalConjugateBordism

/-!
# Conjugation preserves composition, dagger and disjoint union

Duality interchanges the two endpoints identified in a gluing.
The product of the signs from the two changes of frame is −1,
as required by the opposite order of the endpoints.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalDiagram

open SignModel
open scoped Classical

variable {α β γ δ : Type*}

def dualSwap (u : α → ℤˣ) (v : β → ℤˣ) (w : γ → ℤˣ) :
    Signed ((α ⊕ β) ⊕ (β ⊕ γ)) ((γ ⊕ β) ⊕ (β ⊕ α)) :=
  Signed.comp (Signed.swap (β ⊕ α) (γ ⊕ β))
    (Signed.pair (dualPermutation u v) (dualPermutation v w))

theorem middle_dualSwap (u : α → ℤˣ) (v : β → ℤˣ) (w : γ → ℤˣ) (b : β) :
    (middle α γ b).transport (dualSwap u v w) = (middle γ α b).flip := by
  apply SignedEndpointPair.ext
  · rfl
  · rfl
  · change 1 * -v b * (1 * v b) * 1 = -1
    rw [one_mul, one_mul, mul_one, neg_mul, Int.units_mul_self]

theorem joins_dualSwap [Finite β] (u : α → ℤˣ) (v : β → ℤˣ) (w : γ → ℤˣ) :
    (joins α β γ).image (fun s => s.transport (dualSwap u v w)) =
      (joins γ β α).image SignedEndpointPair.flip := by
  simp only [joins, Finset.image_image, Function.comp_def, middle_dualSwap]

/-- Duality reverses composition and preserves the multiset of closed circles. -/
theorem dualPermutation_comp [Finite β] (u : α → ℤˣ) (v : β → ℤˣ) (w : γ → ℤˣ)
    (g : IntervalBordism β γ) (f : IntervalBordism α β) :
    (comp g f).transport (dualPermutation u w) =
      comp (f.transport (dualPermutation u v)) (g.transport (dualPermutation v w)) := by
  apply IntervalDiagram.ext
  apply IntervalGluingData.pad_injective (outer γ β α)
  dsimp only
  have he : ∀ x, (dualSwap u v w).pointEquiv (outer α β γ x) =
      outer γ β α ((dualPermutation u w).pointEquiv x) := by
    rintro (a | c) <;> rfl
  have hw : ∀ x, (dualSwap u v w).weight (outer α β γ x) = (dualPermutation u w).weight x := by
    rintro (a | c) <;> exact one_mul _
  have h : (f.gluingData.sum g.gluingData).Ready (joins α β γ) := joins_ready g f
  rw [transport_gluingData, ← (comp g f).gluingData.pad_transport (outer α β γ)
    (dualSwap u v w) (dualPermutation u w) (outer γ β α) he hw, comp_pad, comp_pad,
    IntervalGluingData.transport_glue _ _ _ h, joins_dualSwap, dualSwap, IntervalGluingData.transport_comp,
    IntervalGluingData.transport_pair, IntervalGluingData.transport_swap, transport_gluingData,
      transport_gluingData]
  exact IntervalGluingData.glue_flip _ _ (joins_ready (f.transport (dualPermutation u v))
    (g.transport (dualPermutation v w)))

theorem conjugateBordism_comp [Finite β] (u : α → ℤˣ) (v : β → ℤˣ) (w : γ → ℤˣ)
    (g : IntervalBordism β γ) (f : IntervalBordism α β) :
    conjugateBordism u w (comp g f) = comp (conjugateBordism v w g) (conjugateBordism u v f) := by
  rw [conjugateBordism, dualPermutation_comp u v w, dag_comp]
  rfl

/-- A simultaneous twist at every endpoint cancels on each interval. -/
private theorem twist_all (p : IntervalDiagram α) : p.transport (Signed.twist α) = p := by
  apply IntervalDiagram.ext
  apply IntervalGluingData.ext
  · rfl
  · funext x
    change (-1 : ℤˣ) * (-1) * p.gluingData.weight x = p.gluingData.weight x
    rw [Int.units_mul_self, one_mul]
  · rfl

theorem conjugateBordism_dag (u : α → ℤˣ) (v : β → ℤˣ) (f : IntervalBordism α β) :
    conjugateBordism v u f.dag = (conjugateBordism u v f).dag := by
  have he : Signed.comp (Signed.swap α β)
      (Signed.comp (dualPermutation v u) (Signed.swap α β)) =
      Signed.comp (Signed.twist (β ⊕ α)) (dualPermutation u v) := by
    apply Signed.ext
    · ext x
      cases x <;> rfl
    · funext x
      cases x <;> simp [Signed.swap, dualPermutation]
  rw [dag_conjugateBordism, conjugateBordism, dag, dag, reflect_transport, reflect_transport, reflect_reflect,
    ← transport_comp, ← transport_comp, Signed.comp_assoc, he, transport_comp, twist_all]

theorem dualPermutation_pair (u : α → ℤˣ) (v : β → ℤˣ) (w : γ → ℤˣ) (z : δ → ℤˣ)
    (f : IntervalBordism α β) (g : IntervalBordism γ δ) :
    (pair f g).transport (dualPermutation (Sum.elim u w) (Sum.elim v z)) =
      pair (f.transport (dualPermutation u v)) (g.transport (dualPermutation w z)) := by
  unfold pair
  rw [← transport_comp, ← transport_pair, ← transport_comp]
  apply congrArg (fun s => (f.sum g).transport s)
  apply Signed.ext
  · apply Equiv.ext
    rintro ((a | b) | (c | d)) <;> rfl
  · funext x
    rcases x with (a | b) | (c | d) <;>
      simp [Signed.comp, Signed.pair, Signed.withPositiveSigns, Equiv.sumSumSumComm, dualPermutation]

theorem conjugateBordism_pair (u : α → ℤˣ) (v : β → ℤˣ) (w : γ → ℤˣ) (z : δ → ℤˣ)
    (f : IntervalBordism α β) (g : IntervalBordism γ δ) :
    conjugateBordism (Sum.elim u w) (Sum.elim v z) (pair f g) =
      pair (conjugateBordism u v f) (conjugateBordism w z g) := by
  rw [conjugateBordism, dualPermutation_pair, dag_pair]
  rfl

end Wormholes.PinPair.IntervalDiagram
