module

public import Wormholes.IntervalLinkedCoordinates
public import Wormholes.IntervalLinkedClosed

/-!
# Commutation of sewing two linked seams
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalGluingData

variable {α : Type*} {p : IntervalGluingData α} {s t : SignedEndpointPair α}

/-- Two separated seams commute when the right end of the first is
matched to the left end of the second. This includes the case where
their other two ends are matched and the sewing creates a closed circle. -/
theorem sew_linked (h : p.Valid) (hs : p.CanGlue s) (ht : p.CanGlue t)
    (hd : s.Sep t) (hl : p.mate s.rightEndpoint = t.leftEndpoint) :
    (p.sew s).sew t = (p.sew t).sew s := by
  apply IntervalGluingData.ext
  · funext x
    exact (sew_linked_coordinates h hs ht hd hl x).1
  · funext x
    exact (sew_linked_coordinates h hs ht hd hl x).2
  · exact sew_linked_closed h hs ht hd hl

end Wormholes.PinPair.IntervalGluingData
