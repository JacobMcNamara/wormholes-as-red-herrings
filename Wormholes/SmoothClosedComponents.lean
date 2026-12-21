module

public import Wormholes.SmoothClassification

/-!
# Intrinsic indexing of the closed circle components, including multiplicity
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology
open scoped Classical Manifold

variable {M : Type*} [TopologicalSpace M]

/-- The point set of a connected component. -/
def part (c : ConnectedComponents M) : Set M :=
  ConnectedComponents.mk ⁻¹' {c}

@[simp] theorem part_mk (x : M) : part (ConnectedComponents.mk x) = connectedComponent x :=
  connectedComponents_preimage_singleton

theorem part_nonempty (c : ConnectedComponents M) : (part c).Nonempty := by
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe c
  exact ⟨x,rfl⟩

theorem part_injective : Function.Injective (part (M := M)) := by
  intro c d h
  obtain ⟨x,hx⟩ := part_nonempty c
  exact (show ConnectedComponents.mk x = c from hx).symm.trans (h ▸ hx : x ∈ part d)

/-- One index per circle. Equal holonomies on different components stay separate. -/
abbrev ClosedPart (B : Set M) := {c : ConnectedComponents M // Disjoint (part c) B}

variable {B : Set M}

namespace ClosedPart

def points (c : ClosedPart B) : Set M := part c.val

theorem is_loop (h : Classified B) (c : ClosedPart B) : Loop B c.points := by
  obtain ⟨x,hx⟩ := ConnectedComponents.surjective_coe c.val
  have he : c.points = connectedComponent x := by rw [points,← hx,part_mk]
  rw [he]
  rcases h.shape x with hs | hl
  · obtain ⟨u,v,_,hu⟩ := hs.ends
    have hu' : u ∈ connectedComponent x ∩ B := by simp [hu]
    exact (Set.disjoint_left.mp c.property (he.symm ▸ hu'.1 : u ∈ c.points) hu'.2).elim
  · exact hl

theorem homeomorphic [T2Space M] (h : Classified B) (c : ClosedPart B) :
    Nonempty (↥c.points ≃ₜ AddCircle (1 : ℝ)) := (c.is_loop h).circle

theorem unique {x : M} (hx : Disjoint (connectedComponent x) B) :
    ∃! c : ClosedPart B, x ∈ c.points := by
  refine ⟨⟨ConnectedComponents.mk x,by rwa [part_mk]⟩,rfl,?_⟩
  intro d hd
  exact Subtype.ext (show ConnectedComponents.mk x = d.val from hd).symm

end ClosedPart

theorem finite_closed_parts [ChartedSpace (EuclideanHalfSpace 1) M] [CompactSpace M] (B : Set M) :
    Finite (ClosedPart B) := by
  let := finite_connectedComponents M
  infer_instance

end Wormholes.SmoothOne
