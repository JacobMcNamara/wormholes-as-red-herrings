module

public import Wormholes.SmoothGlueBase

/-!
# Connected components under endpoint gluing

With finitely many source components, each component is clopen. A compact
source and Hausdorff target make the gluing map a quotient map, so saturated
clopen sets descend. The two components meeting the seam merge; all other
components retain their images as components.
-/

public section

namespace Wormholes.SmoothOne

open Set Topology

variable {M : Type*} [TopologicalSpace M]

/-- A space with finitely many connected components has clopen components. -/
theorem isClopen_component_of_finite [Finite (ConnectedComponents M)] (x : M) :
    IsClopen (connectedComponent x) := by
  let : T1Space (ConnectedComponents M) := ⟨fun c ↦ by
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
    apply ConnectedComponents.isQuotientMap_coe.isClosed_preimage.mp
    simpa only [connectedComponents_preimage_singleton] using
      (isClosed_connectedComponent : IsClosed (connectedComponent z))⟩
  have h := (isClopen_discrete ({ConnectedComponents.mk x} : Set (ConnectedComponents M))).preimage
    ConnectedComponents.continuous_coe
  simpa only [connectedComponents_preimage_singleton] using h

namespace Glue

variable {N : Type*} [TopologicalSpace N] {B : Set M} {C : Set N}
  {a b : B} (gluing : Glue B C a b)
  [CompactSpace M] [T2Space N]

/-- A saturated clopen source set has clopen image under endpoint gluing. -/
theorem saturated_clopen_image {S : Set M} (hS : IsClopen S)
    (hsat : gluing.quotientMap ⁻¹' (gluing.quotientMap '' S) = S) : IsClopen (gluing.quotientMap '' S) := by
  apply (IsQuotientMap.of_surjective_continuous gluing.onto gluing.cont).isClopen_preimage.mp
  rwa [hsat]

variable [Finite (ConnectedComponents M)]

/-- A component not meeting either glued point remains a component. -/
theorem component_away (x : M) (ha : a.val ∉ connectedComponent x)
    (hb : b.val ∉ connectedComponent x) :
    connectedComponent (gluing.quotientMap x) = gluing.quotientMap '' connectedComponent x := by
  have hsat : gluing.quotientMap ⁻¹' (gluing.quotientMap '' connectedComponent x) = connectedComponent x := by
    ext y
    constructor
    · rintro ⟨z, hz, hzy⟩
      rcases (gluing.fiber z y).mp hzy with h | ⟨hza, _⟩ | ⟨hzb, _⟩
      · exact h ▸ hz
      · exact (ha (hza ▸ hz)).elim
      · exact (hb (hzb ▸ hz)).elim
    · intro hy
      exact ⟨y, hy, rfl⟩
  have hcl := gluing.saturated_clopen_image (isClopen_component_of_finite x) hsat
  exact (hcl.connectedComponent_subset ⟨x, mem_connectedComponent, rfl⟩).antisymm
    (gluing.cont.image_connectedComponent_subset x)

/-- The component of the seam is the image of the union of the two marked components. -/
theorem component_seam : connectedComponent (gluing.quotientMap a.val) =
    gluing.quotientMap '' (connectedComponent a.val ∪ connectedComponent b.val) := by
  have hsat : gluing.quotientMap ⁻¹' (gluing.quotientMap '' (connectedComponent a.val ∪ connectedComponent
    b.val)) =
      connectedComponent a.val ∪ connectedComponent b.val := by
    ext y
    constructor
    · rintro ⟨z, hz, hzy⟩
      rcases (gluing.fiber z y).mp hzy with h | ⟨_, hyb⟩ | ⟨_, hya⟩
      · exact h ▸ hz
      · rw [hyb]
        exact Or.inr mem_connectedComponent
      · rw [hya]
        exact Or.inl mem_connectedComponent
    · intro hy
      exact ⟨y, hy, rfl⟩
  have hcl := gluing.saturated_clopen_image
    ((isClopen_component_of_finite a.val).union (isClopen_component_of_finite b.val)) hsat
  have ha : IsConnected (gluing.quotientMap '' connectedComponent a.val) :=
    isConnected_connectedComponent.image gluing.quotientMap gluing.cont.continuousOn
  have hb : IsConnected (gluing.quotientMap '' connectedComponent b.val) :=
    isConnected_connectedComponent.image gluing.quotientMap gluing.cont.continuousOn
  have hm : ((gluing.quotientMap '' connectedComponent a.val) ∩
      (gluing.quotientMap '' connectedComponent b.val)).Nonempty :=
    ⟨gluing.quotientMap a.val, ⟨a.val, mem_connectedComponent, rfl⟩,
      ⟨b.val, mem_connectedComponent, gluing.seam.symm⟩⟩
  have hc : IsConnected (gluing.quotientMap '' (connectedComponent a.val ∪ connectedComponent b.val)) := by
    rw [image_union]
    exact ha.union hm hb
  have hx : gluing.quotientMap a.val ∈ gluing.quotientMap '' (connectedComponent a.val ∪ connectedComponent
    b.val) :=
    ⟨a.val, Or.inl mem_connectedComponent, rfl⟩
  exact (hcl.connectedComponent_subset hx).antisymm (hc.subset_connectedComponent hx)

end Glue

end Wormholes.SmoothOne
