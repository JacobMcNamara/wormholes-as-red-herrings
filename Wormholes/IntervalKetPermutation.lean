module

public import Wormholes.IntervalConjugateBordism
public import Wormholes.IntervalAssociative

/-!
# Relabeling the three diagrams in naturality of the ket bordism
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open scoped Classical
variable {α β : Type*}

open SignModel
variable {γ δ : Type*}

namespace IntervalDiagram
namespace Natural

open Triple

abbrev Target (α β γ δ : Type*) :=
  (Empty ⊕ (γ ⊕ β)) ⊕ ((γ ⊕ β) ⊕ (δ ⊕ α))

/-- Reorder (f,b,g) as (b,g,f), form |b⟩_Bord and replace f by (f̄)†. In particular the two identifications on the common β boundary
have opposite signs. -/
def layout (u : α → ℤˣ) (v : β → ℤˣ) (γ δ : Type*) :
    Signed (Space α β γ δ) (Target α β γ δ) :=
  Signed.comp
    (Signed.pair (ketPermutation v γ)
      (Signed.comp (Signed.withPositiveSigns (Equiv.sumSumSumComm γ δ β α))
        (Signed.pair (Signed.ident (γ ⊕ δ)) (dualPermutation u v))))
    (Signed.comp (Signed.assoc (β ⊕ γ) (γ ⊕ δ) (α ⊕ β))
      (Signed.swap (α ⊕ β) ((β ⊕ γ) ⊕ (γ ⊕ δ))))

variable (u : α → ℤˣ) (v : β → ℤˣ)

theorem layout_sum (f : IntervalBordism α β) (g : IntervalBordism γ δ) (b : IntervalBordism β γ) :
    (f.gluingData.sum (b.gluingData.sum g.gluingData)).transport (layout u v γ δ) =
      (ketBordism v γ b).gluingData.sum (g.pair (conjugateBordism u v f).dag).gluingData := by
  rw [layout, IntervalGluingData.transport_comp, IntervalGluingData.transport_comp,
    IntervalGluingData.transport_swap, IntervalGluingData.transport_assoc,
    IntervalGluingData.transport_pair, IntervalGluingData.transport_comp, IntervalGluingData.transport_pair,
      IntervalGluingData.transport_ident,
    ketBordism_apply, dag_conjugateBordism, pair_gluingData, transport_gluingData, transport_gluingData]

theorem layout_first (γ δ : Type*) (x : β) :
    ((middle α δ x).map (right α β γ δ)).flip.transport (layout u v γ δ) =
      middle Empty (δ ⊕ α) (Sum.inr (α := γ) x) := by
  apply SignedEndpointPair.ext
  · rfl
  · rfl
  · simp [layout, Signed.pair, Signed.assoc, Signed.swap, middle, dualPermutation,
      ketPermutation, SignedEndpointPair.flip, Triple.right, outer, Equiv.sumSumSumComm, Int.units_mul_self]

theorem layout_second (δ : Type*) (x : γ) :
    ((middle α δ x).map (left α β γ δ)).transport (layout u v γ δ) =
      middle Empty (δ ⊕ α) (Sum.inl (β := β) x) := by
  apply SignedEndpointPair.ext
  · rfl
  · rfl
  · rfl

def ends (α β γ δ : Type*) : (α ⊕ δ) ↪ Space α β γ δ :=
  (outer α β δ).trans (right α β γ δ)

theorem layout_ends (γ δ : Type*) (x : α ⊕ δ) :
    (layout u v γ δ).pointEquiv (ends α β γ δ x) =
      outer Empty (γ ⊕ β) (δ ⊕ α) ((ketPermutation u δ).pointEquiv x) := by
  cases x <;> rfl

theorem layout_weight (γ δ : Type*) (x : α ⊕ δ) :
    (layout u v γ δ).weight (ends α β γ δ x) = (ketPermutation u δ).weight x := by
  cases x <;> simp [layout, ends, Signed.pair, Signed.assoc, Signed.swap, dualPermutation,
    ketPermutation, Triple.right, outer, Equiv.sumSumSumComm]

end Natural

end IntervalDiagram

end Wormholes.PinPair
