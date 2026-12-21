module

public import Wormholes.IntervalIndependent
public import Wormholes.IntervalLinkedPairs
public import Wormholes.IntervalValid
public import Wormholes.IntervalFlip

/-!
# Commuting two disjoint seams, including all newly closed circles
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open scoped Classical
variable {α β : Type*}

namespace IntervalGluingData

def Commutes (p : IntervalGluingData α) (s t : SignedEndpointPair α) : Prop :=
  (p.sew s).sew t = (p.sew t).sew s

variable {p : IntervalGluingData α} {s t : SignedEndpointPair α}

theorem commute_flip_left (h : p.Valid) (hs : p.CanGlue s) (ht : p.CanGlue t) (hd : s.Sep t) :
    p.Commutes s.flip t ↔ p.Commutes s t := by
  unfold Commutes
  rw [sew_flip h hs, sew_flip (h.sew ht) (can_sew h ht hs hd.symm)]

theorem commute_flip_right (h : p.Valid) (hs : p.CanGlue s) (ht : p.CanGlue t) (hd : s.Sep t) :
    p.Commutes s t.flip ↔ p.Commutes s t := by
  unfold Commutes
  rw [sew_flip h ht, sew_flip (h.sew hs) (can_sew h hs ht hd)]

theorem sew_comm (h : p.Valid) (hs : p.CanGlue s) (ht : p.CanGlue t) (hd : s.Sep t) :
    (p.sew s).sew t = (p.sew t).sew s := by
  change p.Commutes s t
  by_cases h₁ : p.mate s.rightEndpoint = t.leftEndpoint
  · exact sew_linked h hs ht hd h₁
  by_cases h₂ : p.mate s.rightEndpoint = t.rightEndpoint
  · exact (commute_flip_right h hs ht hd).mp (sew_linked h hs ht.flip hd.flip_right h₂)
  by_cases h₃ : p.mate s.leftEndpoint = t.leftEndpoint
  · exact (commute_flip_left h hs ht hd).mp (sew_linked h hs.flip ht hd.flip_left h₃)
  by_cases h₄ : p.mate s.leftEndpoint = t.rightEndpoint
  · apply (commute_flip_left h hs ht hd).mp
    apply (commute_flip_right h hs.flip ht hd.flip_left).mp
    exact sew_linked h hs.flip ht.flip hd.flip_left.flip_right h₄
  exact sew_independent h hd ⟨⟨h₃,h₄⟩,h₁,h₂⟩

end IntervalGluingData

end Wormholes.PinPair
