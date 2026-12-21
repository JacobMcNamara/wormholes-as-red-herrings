module

public import Wormholes.SmoothGlueBase

/-! # The boundary pairing after identifying two boundary points -/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne.Glue

open Set Topology

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {B : Set M} {C : Set N} {a b : B} (gluing : Glue B C a b)

/-- A retained boundary point in the target component is its other endpoint. -/
theorem mate_of_mem (k : Classified C) (x : C) (y : B)
    (hy : y ≠ gluing.boundaryEmbedding x) (ha : y ≠ a) (hb : y ≠ b)
    (hc : gluing.quotientMap y.val ∈ connectedComponent x.val) : gluing.boundaryEmbedding (k.mate x) = y := by
  obtain ⟨z,hz⟩ := (gluing.keep y).mpr ⟨ha,hb⟩
  have hm : k.mate x = z := (k.mate_iff x z).mpr ⟨by
    intro he
    exact hy (hz.symm.trans (congrArg gluing.boundaryEmbedding he)), by
    rw [← gluing.boundary z,hz]
    exact hc⟩
  rw [hm,hz]

theorem mate_left (h : Classified B) (k : Classified C) (x : C)
    (he : h.mate (gluing.boundaryEmbedding x) = a) : gluing.boundaryEmbedding (k.mate x) = h.mate b := by
  have hb : h.mate a = gluing.boundaryEmbedding x :=
    (congrArg h.mate he).symm.trans (h.mate_mate (gluing.boundaryEmbedding x))
  apply gluing.mate_of_mem k x (h.mate b)
  · intro hy
    have : b = a := by
      simpa only [h.mate_mate,he] using congrArg h.mate hy
    exact gluing.ne this.symm
  · intro hy
    have : b = gluing.boundaryEmbedding x := by
      simpa only [h.mate_mate,hb] using congrArg h.mate hy
    exact (gluing.away x).2 this.symm
  · exact h.mate_ne b
  · have ha : gluing.quotientMap a.val ∈ connectedComponent x.val := by
      have hm := gluing.cont.mapsTo_connectedComponent (gluing.boundaryEmbedding x).val (h.mate_mem
        (gluing.boundaryEmbedding x))
      simpa only [he,gluing.boundary] using hm
    have hm := gluing.cont.mapsTo_connectedComponent b.val (h.mate_mem b)
    rw [← gluing.seam,← connectedComponent_eq ha] at hm
    exact hm

theorem mate_right (h : Classified B) (k : Classified C) (x : C)
    (he : h.mate (gluing.boundaryEmbedding x) = b) : gluing.boundaryEmbedding (k.mate x) = h.mate a := by
  have ha : h.mate b = gluing.boundaryEmbedding x :=
    (congrArg h.mate he).symm.trans (h.mate_mate (gluing.boundaryEmbedding x))
  apply gluing.mate_of_mem k x (h.mate a)
  · intro hy
    have : a = b := by
      simpa only [h.mate_mate,he] using congrArg h.mate hy
    exact gluing.ne this
  · exact h.mate_ne a
  · intro hy
    have : a = gluing.boundaryEmbedding x := by
      simpa only [h.mate_mate,ha] using congrArg h.mate hy
    exact (gluing.away x).1 this.symm
  · have hb : gluing.quotientMap b.val ∈ connectedComponent x.val := by
      have hm := gluing.cont.mapsTo_connectedComponent (gluing.boundaryEmbedding x).val (h.mate_mem
        (gluing.boundaryEmbedding x))
      simpa only [he,gluing.boundary] using hm
    have hm := gluing.cont.mapsTo_connectedComponent a.val (h.mate_mem a)
    rw [gluing.seam,← connectedComponent_eq hb] at hm
    exact hm

theorem mate_other (h : Classified B) (k : Classified C) (x : C)
    (hl : h.mate (gluing.boundaryEmbedding x) ≠ a) (hr : h.mate (gluing.boundaryEmbedding x) ≠ b) :
    gluing.boundaryEmbedding (k.mate x) = h.mate (gluing.boundaryEmbedding x) := by
  apply gluing.mate_of_mem k x (h.mate (gluing.boundaryEmbedding x)) (h.mate_ne (gluing.boundaryEmbedding
    x)) hl hr
  have hm := gluing.cont.mapsTo_connectedComponent (gluing.boundaryEmbedding x).val (h.mate_mem
    (gluing.boundaryEmbedding x))
  simpa only [gluing.boundary] using hm

end Wormholes.SmoothOne.Glue
