module

public import Wormholes.GermGluingChart
public import Mathlib.Topology.Separation.Hausdorff

/-!
# The boundary after gluing

Away from the common boundary, compactness of the other
region gives a neighborhood disjoint from its image. On this
neighborhood membership in the glued region is the original
condition. Where the two sides together fill a neighborhood
there is no boundary left.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.GluingChart

open Set Filter
open scoped Topology

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [T2Space Z] {S K : Set X} {T L : Set Y} {p : Map S T} (c : GluingChart p K L Z)

omit [T2Space Z] in
private theorem germ_union (e : OpenPartialHomeomorph X Z) (he : K ⊆ e.source)
    {W : Set Z} (hw : IsClosed W) (x : X) (hx : x ∈ K) (h : e x ∉ W) :
    ∀ᶠ y in 𝓝 x, e y ∈ e '' K ∪ W ↔ y ∈ K := by
  have hv : ∀ᶠ y in 𝓝 x, e y ∉ W :=
    (e.continuousAt (he hx)).tendsto.eventually (hw.isOpen_compl.eventually_mem h)
  filter_upwards [hv,e.open_source.mem_nhds (he hx)] with y hy hs
  constructor
  · rintro (⟨z,hz,hzy⟩ | hw')
    · exact (e.injOn (he hz) hs hzy) ▸ hz
    · exact (hy hw').elim
  · exact fun hky => Or.inl ⟨y,hky,rfl⟩

theorem left_germ (_hK : IsCompact K) (hL : IsCompact L) (x : X) (hx : x ∈ K \ S) :
    ∀ᶠ y in 𝓝 x, c.left y ∈ c.support ↔ y ∈ K := by
  refine germ_union c.left c.first (c.compact_right hL).isClosed x hx.1 ?_
  rintro ⟨y,hy,he⟩
  exact hx.2 ((c.overlap x hx.1 y hy).mp he.symm).1

theorem right_germ (hK : IsCompact K) (_hL : IsCompact L) (y : Y) (hy : y ∈ L \ T) :
    ∀ᶠ z in 𝓝 y, c.right z ∈ c.support ↔ z ∈ L := by
  rw [support,union_comm]
  refine germ_union c.right c.second (c.compact_left hK).isClosed y hy.1 ?_
  rintro ⟨x,hx,he⟩
  obtain ⟨hs,rfl⟩ := (c.overlap x hx y hy.1).mp he
  exact hy.2 (p.maps hs)

theorem left_interior_iff (hK : IsCompact K) (hL : IsCompact L) (x : X) (hx : x ∈ K \ S) :
    c.left x ∈ interior c.support ↔ x ∈ interior K := by
  rw [mem_interior_iff_mem_nhds, mem_interior_iff_mem_nhds, ← c.left.map_nhds_eq (c.first hx.1)]
  exact eventually_congr (c.left_germ hK hL x hx)

theorem right_interior_iff (hK : IsCompact K) (hL : IsCompact L) (y : Y) (hy : y ∈ L \ T) :
    c.right y ∈ interior c.support ↔ y ∈ interior L := by
  rw [mem_interior_iff_mem_nhds, mem_interior_iff_mem_nhds, ← c.right.map_nhds_eq (c.second hy.1)]
  exact eventually_congr (c.right_germ hK hL y hy)

variable [T2Space X] [T2Space Y]

theorem frontier_eq (hK : IsCompact K) (hL : IsCompact L) (hS : S ⊆ K) (hT : T ⊆ L)
    (hf : ∀ᶠ x in 𝓝ˢ S, x ∈ K ∨ p.partialHomeomorph x ∈ L) :
    frontier c.support = c.left '' (frontier K \ S) ∪ c.right '' (frontier L \ T) := by
  apply Subset.antisymm
  · intro z hz
    have hm := (c.compact hK hL).isClosed.frontier_subset hz
    have hn : z ∉ (c.left '' K) ∩ (c.right '' L) := by
      rw [c.intersection hS hT]
      exact fun h => hz.2 (c.gluingSubset_interior hS hf h)
    rcases hm with ⟨x,hx,rfl⟩ | ⟨y,hy,rfl⟩
    · have hs : x ∉ S := fun h => hn ⟨⟨x,hx,rfl⟩,
        ⟨p.partialHomeomorph x,hT (p.maps h),(c.gluingSubset_eq x h).symm⟩⟩
      exact Or.inl ⟨x,⟨⟨subset_closure hx,
        fun h => hz.2 ((c.left_interior_iff hK hL x ⟨hx,hs⟩).mpr h)⟩,hs⟩,rfl⟩
    · have ht : y ∉ T := fun h => hn
        ⟨image_mono hS (c.gluingSubset_image.symm.subset ⟨y,h,rfl⟩),⟨y,hy,rfl⟩⟩
      exact Or.inr ⟨y,⟨⟨subset_closure hy,
        fun h => hz.2 ((c.right_interior_iff hK hL y ⟨hy,ht⟩).mpr h)⟩,ht⟩,rfl⟩
  · rintro _ (⟨x,⟨hx,hs⟩,rfl⟩ | ⟨y,⟨hy,ht⟩,rfl⟩)
    · have hk := hK.isClosed.frontier_subset hx
      exact ⟨subset_closure (Or.inl ⟨x,hk,rfl⟩),
        fun h => hx.2 ((c.left_interior_iff hK hL x ⟨hk,hs⟩).mp h)⟩
    · have hl := hL.isClosed.frontier_subset hy
      exact ⟨subset_closure (Or.inr ⟨y,hl,rfl⟩),
        fun h => hy.2 ((c.right_interior_iff hK hL y ⟨hl,ht⟩).mp h)⟩

end Wormholes.Spatial.Germ.GluingChart
