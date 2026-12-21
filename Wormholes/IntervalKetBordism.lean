module

public import Wormholes.IntervalDagger
public import Wormholes.IntervalPointTraces

/-!
# The endpoints of the ket bordism (3.31)

For f : A → B the ket |f⟩_Bord has empty input and output B ⊔ Ā.
In an interval diagram the points of A and Ā agree. The signed permutation
records the change of frame on those points.
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open scoped Classical
variable {α β : Type*}

open SignModel
variable {γ δ : Type*}

namespace IntervalDiagram
/-- Put B before Ā and use the weights `u` on Ā. -/
def ketPermutation (u : α → ℤˣ) (β : Type*) : Signed (α ⊕ β) (Empty ⊕ (β ⊕ α)) :=
  ⟨(Equiv.sumComm α β).trans (Equiv.emptySum Empty _).symm, Sum.elim u (fun _ => 1)⟩

def daggerPermutation (u : α → ℤˣ) (β : Type*) : Signed (β ⊕ α) ((β ⊕ α) ⊕ Empty) :=
  ⟨(Equiv.sumEmpty _ Empty).symm, Sum.elim (fun _ => 1) u⟩

def ketBordism (u : α → ℤˣ) (β : Type*) : IntervalBordism α β ≃ IntervalBordism Empty (β ⊕ α) :=
  reindex (ketPermutation u β)

theorem ketBordism_apply (u : α → ℤˣ) (f : IntervalBordism α β) :
    ketBordism u β f = f.transport (ketPermutation u β) := rfl

theorem ketBordism_dag (u : α → ℤˣ) (f : IntervalBordism α β) :
    (ketBordism u β f).dag = f.dag.transport (daggerPermutation u β) := by
  rw [ketBordism_apply,dag,dag,reflect_transport,← transport_comp,← transport_comp]
  apply congrArg (fun v => f.reflect.transport v)
  apply Signed.ext
  · ext x
    cases x <;> rfl
  · funext x
    cases x <;> simp [Signed.swap,ketPermutation,daggerPermutation]

def shift (u : α → ℤˣ) (β : Type*) :
    Signed ((α ⊕ β) ⊕ (β ⊕ α)) ((Empty ⊕ (β ⊕ α)) ⊕ ((β ⊕ α) ⊕ Empty)) :=
  Signed.pair (ketPermutation u β) (daggerPermutation u β)

theorem shift_sum (u : α → ℤˣ) (f g : IntervalBordism α β) :
    (g.gluingData.sum f.dag.gluingData).transport (shift u β) =
      (ketBordism u β g).gluingData.sum (ketBordism u β f).dag.gluingData := by
  rw [shift, IntervalGluingData.transport_pair, ketBordism_dag, ketBordism_apply, transport_gluingData, transport_gluingData]

theorem shift_middle (u : α → ℤˣ) (b : β) :
    (middle α α b).transport (shift u β) = middle Empty Empty (Sum.inl (β := α) b) := by
  apply SignedEndpointPair.ext
  · rfl
  · rfl
  · exact mul_one _ |>.trans (mul_one _)

theorem shift_last (u : α → ℤˣ) (β : Type*) (a : α) :
    ((loop (-1) a).map (outer α β α)).flip.transport (shift u β) =
      middle Empty Empty (Sum.inr (α := β) a) := by
  apply SignedEndpointPair.ext
  · rfl
  · rfl
  · change u a * u a * -(-1) = 1
    rw [Int.units_mul_self,neg_neg,mul_one]

end IntervalDiagram

end Wormholes.PinPair
