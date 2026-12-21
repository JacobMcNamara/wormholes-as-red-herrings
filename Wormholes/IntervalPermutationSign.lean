module

public import Wormholes.IntervalPermSplit
public import Wormholes.IntervalSwitch

/-!
# The effect of a permutation on a completely glued diagram
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open scoped Classical
variable {α β : Type*}

open SignModel
variable {γ δ : Type*}

namespace IntervalDiagram
variable {ι : Type*} [Finite α] [IsEmpty ι]

theorem perm_partitionSign_swap (p : IntervalDiagram ((ι ⊕ α) ⊕ (α ⊕ ι)))
    (σ : Equiv.Perm α) (x y : α) (h : x ≠ y) :
    (p.gluingData.glue (permJoins ι (σ * Equiv.swap x y))).closed.partitionSign =
      -(p.gluingData.glue (permJoins ι σ)).closed.partitionSign := by
  rw [perm_split_swap p σ x y h, perm_split p σ x y h]
  exact IntervalGluingData.switch_partitionSign (except_ready p σ x y).result_valid
    (.inl (.inr x)) (.inr (.inl (σ x))) (.inl (.inr y)) (.inr (.inl (σ y)))
    (except_can_left p σ x y) (except_can_right p σ x y) (permSeam_sep ι σ h)
    (except_active p σ x y)

/-- The multiplier depends only on the permutation. It acts uniformly
on every matching and on every choice of closed components. -/
theorem perm_multiplier (ι : Type*) [IsEmpty ι] (σ : Equiv.Perm α) :
    ∃ k : ℤ, ∀ p : IntervalDiagram ((ι ⊕ α) ⊕ (α ⊕ ι)),
      (p.gluingData.glue (permJoins ι σ)).closed.partitionSign =
        k * (p.gluingData.glue (joins ι α ι)).closed.partitionSign := by
  induction σ using Equiv.Perm.swap_induction_on' with
  | one => exact ⟨1,fun _ => (one_mul _).symm⟩
  | mul_swap σ x y h ih =>
    obtain ⟨k,hk⟩ := ih
    exact ⟨-k,fun p => by rw [perm_partitionSign_swap p σ x y h,hk p,neg_mul]⟩

end IntervalDiagram

end Wormholes.PinPair
