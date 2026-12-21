module

public import Wormholes.SmoothShape
public import Wormholes.SmoothCircle

/-!
# Topological classification with boundary of every connected component
-/

@[expose] public noncomputable section

namespace Wormholes.SmoothOne

open Set Topology
open scoped Classical Manifold

variable {M : Type*} [TopologicalSpace M]

theorem Segment.ends {B C : Set M} (h : Segment B C) :
    ∃ u v : M, u ≠ v ∧ C ∩ B = {u,v} := by
  obtain ⟨a,_,he⟩ := h
  exact ⟨_,_,a.left_ne_right,he⟩

theorem Segment.interval {B C : Set M} (h : Segment B C) :
    Nonempty (↥C ≃ₜ unitInterval) := by
  obtain ⟨a,rfl,_⟩ := h
  exact ⟨a.intervalHomeomorph⟩

theorem Loop.circle [T2Space M] {B C : Set M} (h : Loop B C) :
    Nonempty (↥C ≃ₜ AddCircle (1 : ℝ)) := by
  obtain ⟨a,b,hab,hba,hi,rfl,_⟩ := h
  exact ⟨a.circleHomeomorph b hab hba hi⟩

theorem Loop.disjoint {B C : Set M} (h : Loop B C) : Disjoint C B := by
  obtain ⟨_,_,_,_,_,_,hd⟩ := h
  exact hd

/-- Topological classification of the components of a compact one-manifold
with boundary. The two types are distinguished by the boundary intersection. -/
theorem classification [T2Space M] [ChartedSpace (EuclideanHalfSpace 1) M]
    [IsManifold (𝓡∂ 1) 1 M] [CompactSpace M] (x : M) :
    (Nonempty (↥(connectedComponent x) ≃ₜ unitInterval) ∧
        ∃ u v : M, u ≠ v ∧ connectedComponent x ∩ (𝓡∂ 1).boundary M = {u,v}) ∨
    (Nonempty (↥(connectedComponent x) ≃ₜ AddCircle (1 : ℝ)) ∧
        Disjoint (connectedComponent x) ((𝓡∂ 1).boundary M)) := by
  rcases component_shape x with h|h
  · exact Or.inl ⟨h.interval,h.ends⟩
  · exact Or.inr ⟨h.circle,h.disjoint⟩

end Wormholes.SmoothOne
