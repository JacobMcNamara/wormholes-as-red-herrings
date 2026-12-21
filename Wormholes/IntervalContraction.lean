module

public import Wormholes.IntervalFork

/-!
# Both orientations of the contraction for an arbitrary finite type
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open scoped Classical
variable {α β : Type*}

open SignModel IntervalDiagram

namespace Snake
variable [Finite α]

omit [Finite α] in
theorem ident_of_paths (f : IntervalBordism α α) (h : ∀ i, f.gluingData.Edge (.inl i) (.inr i) 1)
    (hc : f.gluingData.closed = 1) : f = IntervalDiagram.ident α := by
  have k (i) := (h i).reverse f.valid (by simp)
  apply IntervalDiagram.ext
  apply IntervalGluingData.ext
  · funext x
    rcases x with i|i
    · exact (h i).1
    · exact (k i).1
  · funext x
    rcases x with i|i
    · exact (h i).2
    · exact (k i).2
  · exact hc

theorem contract {w : α → ℤˣ} {f g : IntervalBordism α (LeftAssociatedTriple α)} (hf : First w f)
    (hg : Last w g) :
    comp f.dag g = IntervalDiagram.ident α := by
  obtain ⟨he,hc⟩ := glued (joins_ready_gluingData f.dag g) (along_pair hf hg)
  rw [← comp_pad] at he hc
  apply ident_of_paths
  · intro i
    have ht : ((comp f.dag g).gluingData.pad (outer α (LeftAssociatedTriple α) α)).Edge
        (outer α (LeftAssociatedTriple α) α (.inl i)) (outer α (LeftAssociatedTriple α) α (.inr i)) 1 := he i
    rw [IntervalGluingData.Edge,IntervalGluingData.pad_mate,IntervalGluingData.pad_weight] at ht
    exact ⟨(outer α (LeftAssociatedTriple α) α).injective ht.1,ht.2⟩
  · rw [IntervalGluingData.pad_closed,IntervalGluingData.sum_closed,dag_gluingData,IntervalGluingData.transport_closed,IntervalGluingData.reflect_closed,
      hg.closed,hf.closed,one_mul] at hc
    exact hc

theorem rebracket_contract (g f : IntervalBordism α (RightAssociatedTriple α)) :
    comp (rebracket g).dag (rebracket f) = comp g.dag f := by
  rw [rebracket,rebracket,post,post,dag_transport,← transport_compose,
    Signed.pair_ident,transport_ident]

theorem contract_right {w : α → ℤˣ} {f g : IntervalBordism α (RightAssociatedTriple α)}
    (hf : Last w (rebracket f)) (hg : First w (rebracket g)) :
    comp f.dag g = IntervalDiagram.ident α := by
  have hh := contract hg hf
  rw [rebracket_contract] at hh
  have hr := congrArg IntervalDiagram.dag hh
  rwa [dag_comp,dag_dag,dag_ident] at hr

end Snake

end Wormholes.PinPair
