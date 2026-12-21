module

public import Wormholes.SmoothQuotientShapeJoin
public import Wormholes.SmoothQuotientShapeClose

/-! # Interval-and-circle classification after identifying two boundary points -/

public section

namespace Wormholes.SmoothOne.Glue

open Set Topology

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {B : Set M} {C : Set N} {a b : B} (gluing : Glue B C a b)
  [CompactSpace M] [T2Space N] [Finite (ConnectedComponents M)]

theorem seam_shape (h : Classified B) :
    Segment C (connectedComponent (gluing.quotientMap a.val)) ∨
      Loop C (connectedComponent (gluing.quotientMap a.val)) := by
  classical
  by_cases he : h.mate a = b
  · right
    rw [gluing.seam, gluing.seamPart_component h he]
    exact gluing.loop_of_mate h he
  · left
    rw [gluing.component_seam]
    exact gluing.segment_of_mate_ne h he

include gluing in
/-- Identifying precisely two marked boundary points preserves the
classification of every connected component as an interval or a circle. -/
theorem classified (h : Classified B) : Classified C := by
  classical
  constructor
  intro y
  obtain ⟨x, rfl⟩ := gluing.onto y
  by_cases ha : a.val ∈ connectedComponent x
  · rw [connectedComponent_eq (gluing.cont.mapsTo_connectedComponent x ha)]
    exact gluing.seam_shape h
  by_cases hb : b.val ∈ connectedComponent x
  · rw [connectedComponent_eq (gluing.cont.mapsTo_connectedComponent x hb), ← gluing.seam]
    exact gluing.seam_shape h
  rw [gluing.component_away x ha hb]
  exact (h.shape x).imp (fun hs => gluing.segment_away hs ha hb)
    (fun hs => gluing.loop_away hs ha hb)

end Wormholes.SmoothOne.Glue
