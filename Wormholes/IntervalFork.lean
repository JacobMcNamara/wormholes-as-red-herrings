module

public import Wormholes.IntervalSnakeJoin

/-!
# Coordinate descriptions of the two cylinder insertions
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open scoped Classical
variable {α β : Type*}

open SignModel IntervalDiagram

namespace Snake
abbrev RightAssociatedTriple (α : Type*) := α ⊕ (α ⊕ α)

def rebracket (f : IntervalBordism α (RightAssociatedTriple α)) : IntervalBordism α (LeftAssociatedTriple α) :=
  post (Signed.reassoc α α α) f

/-- The input continues to the third output. -/
structure First (w : α → ℤˣ) (f : IntervalBordism α (LeftAssociatedTriple α)) : Prop where
  interval : ∀ i, f.gluingData.Edge (.inl i) (.inr (thirdInclusion i)) 1
  cup : ∀ i, f.gluingData.Edge (.inr (firstInclusion i)) (.inr (secondInclusion i)) (w i)
  closed : f.gluingData.closed = 1

/-- The input continues to the first output. -/
structure Last (w : α → ℤˣ) (f : IntervalBordism α (LeftAssociatedTriple α)) : Prop where
  interval : ∀ i, f.gluingData.Edge (.inl i) (.inr (firstInclusion i)) 1
  cup : ∀ i, f.gluingData.Edge (.inr (secondInclusion i)) (.inr (thirdInclusion i)) (w i)
  closed : f.gluingData.closed = 1

theorem along_pair {w : α → ℤˣ} {f g : IntervalBordism α (LeftAssociatedTriple α)} (hf : First w f)
    (hg : Last w g) (i : α) :
    Along (g.gluingData.sum f.dag.gluingData) i (w i) := by
  have he := (hf.interval i).reverse f.valid (by simp)
  have hw (x : (LeftAssociatedTriple α) ⊕ α) : f.dag.gluingData.weight x = -f.gluingData.weight
    (Sum.swap x) := by
    change (1 : ℤˣ) * 1 * f.gluingData.reflect.weight (Sum.swap x) = _
    rw [one_mul,one_mul,IntervalGluingData.reflect_weight_active _ _ (f.full _)]
  refine ⟨⟨congrArg Sum.inl (hg.interval i).1,(hg.interval i).2⟩, ⟨?_,?_⟩,
    ⟨congrArg Sum.inl (hg.cup i).1,(hg.cup i).2⟩, ⟨?_,?_⟩⟩
  · exact congrArg (fun z => (Sum.inr (Sum.swap z) : Space α)) (hf.cup i).1
  · change f.dag.gluingData.weight (.inl (firstInclusion i)) = _
    rw [hw,Sum.swap_inl,(hf.cup i).2]
  · exact congrArg (fun z => (Sum.inr (Sum.swap z) : Space α)) he.1
  · change f.dag.gluingData.weight (.inl (thirdInclusion i)) = _
    rw [hw,Sum.swap_inl,he.2,neg_neg]

end Snake

end Wormholes.PinPair
