module

public import Wormholes.IntervalGramPermutation
public import Wormholes.IntervalNorm

/-!
# Factorization of every finite interval reflection pairing
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open scoped Classical
variable {α β : Type*}

open SignModel
variable {γ δ : Type*}

namespace IntervalDiagram
variable [Finite α]

@[simp] theorem gram_self (f : IntervalBordism Empty α) : gram f f = 1 := norm_partitionSign f

/-- Interchanging the two copies of a boundary in a double overlap
has a multiplier independent of the matching. Evaluating on two
identical unit-norm copies shows that it is +1. -/
theorem gram_exchange (f g h k : IntervalBordism Empty α) :
    gram f k * gram h g = gram f g * gram h k := by
  obtain ⟨z,hz⟩ := gram_multiplier (Empty ⊕ Empty) (Equiv.sumComm α α)
  have he (a b c d : IntervalBordism Empty α) :
      gram a d * gram c b = z * (gram a b * gram c d) := by
    have hm := hz (pair a c) (pair b d)
    change gram (pair a c) (post (Signed.swap α α) (pair b d)) = _ at hm
    rw [post_swap_pair,gram_pair,gram_pair] at hm
    exact hm
  have h1 : 1 = z := by simpa using he f f f f
  rw [he, ← h1,one_mul]

theorem gram_factor (h f g : IntervalBordism Empty α) : gram f g = gram f h * gram g h := by
  rw [gram_symm g h, gram_exchange,gram_self,mul_one]

/-- There is no need to assume any preparation exists. In particular
the statement also covers a boundary with an odd number of points. -/
theorem gram_rank :
    ∃ v : IntervalBordism Empty α → ℤ, ∀ f g, gram f g = v f * v g := by
  by_cases h : Nonempty (IntervalBordism Empty α)
  · obtain ⟨t⟩ := h
    exact ⟨fun f => gram f t, gram_factor t⟩
  · exact ⟨fun _ => 0,fun f => (h ⟨f⟩).elim⟩

end IntervalDiagram

end Wormholes.PinPair
