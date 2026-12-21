module

public import Wormholes.IntervalGluingData

/-!
# The sign of the partition function changes sign under a final two-seam switch
-/

@[expose] public noncomputable section

namespace Wormholes.PinPair.IntervalGluingData

open scoped Classical

variable {α : Type*} {p : IntervalGluingData α}

/-- When only four active endpoints remain, exchanging the two right ends
of the final seams negates the resulting closed-diagram score. -/
theorem switch_partitionSign (h : p.Valid) (a b c d : α)
    (hs : p.CanGlue ⟨a, b, 1⟩) (ht : p.CanGlue ⟨c, d, 1⟩)
    (hd : (SignedEndpointPair.mk a b 1).Sep ⟨c, d, 1⟩)
    (hall : ∀ x, p.mate x ≠ x → x = a ∨ x = b ∨ x = c ∨ x = d) :
    ((p.sew ⟨a, d, 1⟩).sew ⟨c, b, 1⟩).closed.partitionSign =
      -((p.sew ⟨a, b, 1⟩).sew ⟨c, d, 1⟩).closed.partitionSign := by
  rcases hs with ⟨hab, haa, hbb⟩
  rcases ht with ⟨hcd, hcc, hdd⟩
  rcases hd with ⟨⟨hca, hcb⟩, hda, hdb⟩
  have hma := hall (p.mate a) (by rw [h.inv a]; exact haa.symm)
  rcases hma with ha | ha | ha | ha
  · exact (haa ha).elim
  · have hb := h.symm ha
    have hc : p.mate c = d := by
      rcases hall (p.mate c) (by rw [h.inv c]; exact hcc.symm) with hc | hc | hc | hc
      · exact (hcb (h.inj (hc.trans hb.symm))).elim
      · exact (hca (h.inj (hc.trans ha.symm))).elim
      · exact (hcc hc).elim
      · exact hc
    have hd := h.symm hc
    have hwb : p.weight b = -p.weight a := by simpa only [ha] using h.rev a haa
    have hwd : p.weight d = -p.weight c := by simpa only [hc] using h.rev c hcc
    simp [sew, extra, SignedEndpointPair.Away, ha, hb, hc, hd, hwb, hwd,
      hab.symm, hcd, hca, hcb, hda, hdb, hdb.symm]
    ring
  · have hc := h.symm ha
    have hb : p.mate b = d := by
      rcases hall (p.mate b) (by rw [h.inv b]; exact hbb.symm) with hb | hb | hb | hb
      · exact (hcb (h.inj (hc.trans hb.symm))).elim
      · exact (hbb hb).elim
      · exact (hab (h.inj (ha.trans hb.symm))).elim
      · exact hb
    have hd := h.symm hb
    have hwc : p.weight c = -p.weight a := by simpa only [ha] using h.rev a haa
    have hwd : p.weight d = -p.weight b := by simpa only [hb] using h.rev b hbb
    simp [sew, extra, SignedEndpointPair.Away, ha, hb, hc, hd, hwc, hwd,
      hab.symm, hcd, hca, hcb, hda, hdb, hdb.symm]
  · have hd := h.symm ha
    have hb : p.mate b = c := by
      rcases hall (p.mate b) (by rw [h.inv b]; exact hbb.symm) with hb | hb | hb | hb
      · exact (hdb (h.inj (hd.trans hb.symm))).elim
      · exact (hbb hb).elim
      · exact hb
      · exact (hab (h.inj (ha.trans hb.symm))).elim
    have hc := h.symm hb
    have hwd : p.weight d = -p.weight a := by simpa only [ha] using h.rev a haa
    have hwc : p.weight c = -p.weight b := by simpa only [hb] using h.rev b hbb
    simp [sew, extra, SignedEndpointPair.Away, ha, hb, hc, hd, hwd, hwc,
      hab.symm, hcd, hca, hcb, hda, hdb, hdb.symm]
    ring

end Wormholes.PinPair.IntervalGluingData
