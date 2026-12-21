module

public import Wormholes.IntervalSnake

/-!
# The exact path through a cup and a cap
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open scoped Classical
variable {α β : Type*}

open SignModel IntervalDiagram

namespace Snake
variable {p : IntervalGluingData (Space α)} {i : α} {w : ℤˣ}

theorem Along.after (h : Along p i w) {S : Finset α} (hi : i ∉ S) :
    Along (p.glue (seams S)) i w := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  refine ⟨h₁.glue ?_,h₂.glue ?_,h₃.glue ?_,h₄.glue ?_⟩
  all_goals
    intro s hs
    obtain ⟨j,hj,h⟩ := (mem_seams _ _).mp hs
    have hne : i ≠ j := fun e => hi (e.symm ▸ hj)
    simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;>
      simp [SignedEndpointPair.Away,one,two,three,middle,firstInclusion,secondInclusion,thirdInclusion,outgoing,incoming,src,dst,hne]

theorem Along.run (h : Along p i w) (hp : p.Batch (cuts i)) :
    (p.run (cuts i)).Edge (src i) (dst i) 1 ∧ (p.run (cuts i)).closed = p.closed := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  have hx : (one i).Away (src i) := by simp [one,SignedEndpointPair.Away,src,middle]
  have hy : (two i).Away (src i) := by simp [two,SignedEndpointPair.Away,src,middle]
  have hz : (three i).Away (src i) := by simp [three,SignedEndpointPair.Away,src,middle]
  have ha := h₁.join_left (s := one i) h₂ hx
  have hb := h₃.keep (s := one i) (by simp [SignedEndpointPair.Away,one,middle,firstInclusion,secondInclusion,outgoing])
    (by simp [SignedEndpointPair.Away,one,middle,firstInclusion,thirdInclusion,outgoing])
  have hc := h₄.keep (s := one i) (by simp [SignedEndpointPair.Away,one,middle,firstInclusion,thirdInclusion,incoming])
    (by simp [SignedEndpointPair.Away,one,middle,dst])
  have hd := ha.join_right (s := two i) hb hy hp.after.can.1
  have he := hc.keep (s := two i) (by simp [SignedEndpointPair.Away,two,middle,secondInclusion,thirdInclusion,incoming])
    (by simp [SignedEndpointPair.Away,two,middle,dst])
  have hf := hd.join_left (s := three i) he hz
  constructor
  · have eq : (1 * (one i).gluingSign * -w * -(two i).gluingSign * w * (three i).gluingSign * 1) = 1 := by
      simp [one,two,three,middle,Int.units_mul_self]
    rw [eq] at hf
    exact hf
  · simp only [cuts,IntervalGluingData.run_cons,IntervalGluingData.run_nil]
    rw [IntervalGluingData.unchanged_closed hp.after.after.valid hz (.inl hd.1),
      IntervalGluingData.unchanged_closed hp.after.valid hy (.inr ha.1),
      IntervalGluingData.unchanged_closed hp.valid hx (.inl h₁.1)]

end Snake

end Wormholes.PinPair
