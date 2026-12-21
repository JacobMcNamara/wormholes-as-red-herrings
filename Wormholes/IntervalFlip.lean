module

public import Wormholes.IntervalGluingData

/-!
# Reversing a seam preserves a gluing and its complete circle data
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair

open scoped Classical
variable {α β : Type*}

namespace SignedEndpointPair
variable {s t : SignedEndpointPair α}

theorem Sep.flip_left (hd : s.Sep t) : s.flip.Sep t :=
  ⟨(s.flip_away _).mpr hd.1,(s.flip_away _).mpr hd.2⟩

theorem Sep.flip_right (hd : s.Sep t) : s.Sep t.flip :=
  hd.symm.flip_left.symm

end SignedEndpointPair

namespace IntervalGluingData

variable {p : IntervalGluingData α} {s t : SignedEndpointPair α}

theorem CanGlue.flip (h : p.CanGlue s) : p.CanGlue s.flip := ⟨h.1.symm,h.2.2,h.2.1⟩

theorem extra_flip (h : p.Valid) (hs : p.CanGlue s) : p.extra s.flip = p.extra s := by
  unfold extra
  dsimp only [SignedEndpointPair.flip]
  by_cases he : p.mate s.leftEndpoint = s.rightEndpoint
  · simp only [he, h.symm he, ↓reduceIte]
    have hr := h.rev s.leftEndpoint hs.2.1
    rw [he] at hr
    rw [hr, neg_mul, mul_neg]
  · have hn : p.mate s.rightEndpoint ≠ s.leftEndpoint := fun e => he (h.symm e)
    simp only [he, hn, ↓reduceIte]

theorem sew_flip (h : p.Valid) (hs : p.CanGlue s) : p.sew s.flip = p.sew s := by
  apply IntervalGluingData.ext
  · funext x
    simp only [sew, SignedEndpointPair.flip_away]
    dsimp only [SignedEndpointPair.flip]
    by_cases he : p.mate x = s.leftEndpoint
    · simp only [he, hs.1, ↓reduceIte]
    · simp only [he, ↓reduceIte]
  · funext x
    simp only [sew, SignedEndpointPair.flip_away]
    dsimp only [SignedEndpointPair.flip]
    by_cases he : p.mate x = s.leftEndpoint
    · simp only [he, hs.1, ↓reduceIte, neg_neg]
    · simp only [he, ↓reduceIte]
  · exact congrArg (p.closed * ·) (extra_flip h hs)

end IntervalGluingData

end Wormholes.PinPair
