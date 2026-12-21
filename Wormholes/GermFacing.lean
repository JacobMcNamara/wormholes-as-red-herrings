module

public import Wormholes.GermSides
public import Mathlib.Topology.NhdsSet

/-!
# Opposite sides at a common boundary

At an outgoing boundary the interior lies to the past. At an incoming
boundary it lies to the future. Both conditions concern neighborhoods
of the entire slice. A coorientation-preserving identification therefore
puts the two regions on opposite sides, with exactly their slices in common.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ

open Filter
open scoped Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {S K : Set X} {T L : Set Y}

namespace Sides

def Outgoing (s : Sides S) (K : Set X) : Prop :=
  ∀ᶠ x in 𝓝ˢ S, x ∈ K ↔ x ∉ s.future

def Incoming (s : Sides S) (K : Set X) : Prop :=
  ∀ᶠ x in 𝓝ˢ S, x ∈ K ↔ x ∉ s.past

variable {s : Sides S}

theorem Outgoing.reverse (h : s.Outgoing K) : s.reverse.Incoming K := h

theorem Incoming.reverse (h : s.Incoming K) : s.reverse.Outgoing K := h

theorem Outgoing.subset (h : s.Outgoing K) : S ⊆ K := by
  intro x hx
  have he := (eventually_nhdsSet_iff_forall.mp h x hx).self_of_nhds
  exact he.mpr (((s.local_sides x hx).self_of_nhds.1.mp hx).1)

theorem Outgoing.subset_frontier (h : s.Outgoing K) : S ⊆ frontier K := by
  intro x hx
  refine ⟨subset_closure (h.subset hx), ?_⟩
  intro hi
  apply mem_closure_iff_frequently.mp (s.accum_future hx)
  filter_upwards [eventually_nhdsSet_iff_forall.mp h x hx, mem_interior_iff_mem_nhds.mp hi]
    with y he hy
  exact he.mp hy

theorem Outgoing.interior_iff (h : s.Outgoing K) :
    ∀ᶠ x in 𝓝ˢ S, x ∈ interior K ↔ x ∈ s.past := by
  have he : ∀ᶠ y in 𝓝ˢ S,
      (y ∈ S ↔ y ∉ s.future ∧ y ∉ s.past) ∧ ¬(y ∈ s.future ∧ y ∈ s.past) :=
    eventually_nhdsSet_iff_forall.mpr s.local_sides
  filter_upwards [Filter.Eventually.eventually_nhdsSet h, he.eventually_nhdsSet] with x hk hs
  constructor
  · intro hi
    by_contra hp
    have hx := hs.self_of_nhds.1.mpr ⟨hk.self_of_nhds.mp (interior_subset hi),hp⟩
    exact (h.subset_frontier hx).2 hi
  · intro hp
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hk,hs,s.open_past.mem_nhds hp] with y hy hl hpy
    exact hy.mpr fun hfy => hl.2 ⟨hfy,hpy⟩

theorem Outgoing.frontier_iff (h : s.Outgoing K) :
    ∀ᶠ x in 𝓝ˢ S, x ∈ frontier K ↔ x ∈ S := by
  refine eventually_nhdsSet_iff_forall.mpr fun x hx => ?_
  filter_upwards [s.local_sides x hx, eventually_nhdsSet_iff_forall.mp h.interior_iff x hx,
    (eventually_nhdsSet_iff_forall.mp h x hx).eventually_nhds] with y hs hi hk
  refine ⟨fun hy => hs.1.mpr ⟨?_,fun hp => hy.2 (hi.mpr hp)⟩,fun hy => h.subset_frontier hy⟩
  intro hf
  apply mem_closure_iff_frequently.mp hy.1
  filter_upwards [hk,s.open_future.mem_nhds hf] with z hz hzf
  exact fun hzk => hz.mp hzk hzf

theorem Incoming.subset (h : s.Incoming K) : S ⊆ K := h.reverse.subset

theorem Incoming.subset_frontier (h : s.Incoming K) : S ⊆ frontier K :=
  h.reverse.subset_frontier

theorem Incoming.interior_iff (h : s.Incoming K) :
    ∀ᶠ x in 𝓝ˢ S, x ∈ interior K ↔ x ∈ s.future := h.reverse.interior_iff

theorem Incoming.frontier_iff (h : s.Incoming K) :
    ∀ᶠ x in 𝓝ˢ S, x ∈ frontier K ↔ x ∈ S := h.reverse.frontier_iff

end Sides

namespace Map.Carries

variable {p : Map S T} {s : Sides S} {t : Sides T}

theorem pull_incoming (h : p.Carries s t) (hl : t.Incoming L) :
    ∀ᶠ x in 𝓝ˢ S, p.partialHomeomorph x ∈ L ↔ x ∉ s.past := by
  refine eventually_nhdsSet_iff_forall.mpr fun x hx => ?_
  have he := (p.partialHomeomorph.continuousAt (p.source hx)).tendsto.eventually
    (eventually_nhdsSet_iff_forall.mp hl _ (p.maps hx))
  filter_upwards [h x hx,he] with y hy hly
  exact hly.trans (not_congr hy.2.symm)

theorem meet_iff (h : p.Carries s t) (hk : s.Outgoing K) (hl : t.Incoming L) :
    ∀ᶠ x in 𝓝ˢ S, x ∈ K ∧ p.partialHomeomorph x ∈ L ↔ x ∈ S := by
  filter_upwards [hk,h.pull_incoming hl,eventually_nhdsSet_iff_forall.mpr s.local_sides]
    with x hx hy hs
  exact (and_congr hx hy).trans hs.1.symm

theorem meet (h : p.Carries s t) (hk : s.Outgoing K) (hl : t.Incoming L) :
    ∀ᶠ x in 𝓝ˢ S, x ∈ K → p.partialHomeomorph x ∈ L → x ∈ S :=
  (h.meet_iff hk hl).mono fun _ he hx hy => he.mp ⟨hx,hy⟩

theorem fill (h : p.Carries s t) (hk : s.Outgoing K) (hl : t.Incoming L) :
    ∀ᶠ x in 𝓝ˢ S, x ∈ K ∨ p.partialHomeomorph x ∈ L := by
  filter_upwards [hk,h.pull_incoming hl,eventually_nhdsSet_iff_forall.mpr s.local_sides]
    with x hx hy hs
  by_cases hf : x ∈ s.future
  · exact Or.inr (hy.mpr fun hp => hs.2 ⟨hf,hp⟩)
  · exact Or.inl (hx.mpr hf)

end Map.Carries

end Wormholes.Spatial.Germ
