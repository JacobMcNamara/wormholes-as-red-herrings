module

public import Wormholes.GermCollarCut

/-!
# A uniform width for an outward collar

By compactness of the spatial manifold, neighborhoods of all points
at time zero together contain an open strip of positive width. The same width controls
the chart domain, the side occupied by the interior and avoidance of
a closed set away from the slice.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ

open Filter Set
open scoped Topology

variable {B : Type*} [TopologicalSpace B] [CompactSpace B]

theorem uniform_strip {p : ℝ × B → Prop} (h : ∀ b, ∀ᶠ z in 𝓝 ((0 : ℝ),b), p z) :
    ∃ a : ℝ, 0 < a ∧ ∀ s ∈ Ioo (-a) a, ∀ b, p (s,b) := by
  have hz : {(0 : ℝ)} ×ˢ (univ : Set B) ⊆ interior {z | p z} := by
    rintro ⟨s,b⟩ hs
    have h0 : s = 0 := hs.1
    subst s
    exact mem_interior_iff_mem_nhds.mpr (h b)
  obtain ⟨u, v, hu, _, h0, hv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ isOpen_interior hz
  obtain ⟨l, r, hlr, hi⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (hu.mem_nhds (singleton_subset_iff.mp h0))
  refine ⟨min (-l) r, lt_min (neg_pos.mpr hlr.1) hlr.2, ?_⟩
  intro s hs b
  have hl : l ≤ -min (-l) r := by simpa only [neg_neg] using neg_le_neg (min_le_left (-l) r)
  have hs' : s ∈ u := hi ⟨hl.trans_lt hs.1, hs.2.trans_le (min_le_right _ _)⟩
  exact interior_subset (huv (show (s,b) ∈ u ×ˢ v from ⟨hs', hv (mem_univ b)⟩))

variable {X : Type*} [TopologicalSpace X] {K L : Set X}
  {e : OpenPartialHomeomorph (ℝ × B) X}

theorem exists_collarWidth (he : ∀ b, (0,b) ∈ e.source)
    (hk : ∀ b, ∀ᶠ z in 𝓝 ((0 : ℝ),b), e z ∈ K ↔ z.1 ≤ 0)
    (hL : IsClosed L) (hd : Disjoint L (e '' ({(0 : ℝ)} ×ˢ univ))) :
    ∃ a : ℝ, 0 < a ∧ Ioo (-a) a ×ˢ univ ⊆ e.source ∧
      (∀ s ∈ Ioo (-a) a, ∀ b : B, e (s,b) ∈ K ↔ s ≤ 0) ∧
      ∀ r, 0 < r → r < a → Disjoint L (collarBand e r) := by
  have h : ∀ b : B, ∀ᶠ z in 𝓝 ((0 : ℝ),b),
      z ∈ e.source ∧ (e z ∈ K ↔ z.1 ≤ 0) ∧ e z ∉ L := by
    intro b
    have h0 : e (0,b) ∈ Lᶜ := fun hx =>
      disjoint_left.mp hd hx ⟨(0,b), ⟨rfl, mem_univ b⟩, rfl⟩
    filter_upwards [e.open_source.mem_nhds (he b), hk b,
      (e.continuousAt (he b)).preimage_mem_nhds (hL.isOpen_compl.mem_nhds h0)]
      with z hz hK haway using ⟨hz, hK, haway⟩
  obtain ⟨a, ha, hstrip⟩ := uniform_strip h
  refine ⟨a, ha, fun z hz => (hstrip z.1 hz.1 z.2).1,
    fun s hs b => (hstrip s hs b).2.1, ?_⟩
  intro r _ hra
  apply disjoint_left.mpr
  rintro x hx ⟨⟨s,b⟩, hsb, rfl⟩
  have hs : s ∈ Ioo (-a) a := ⟨(neg_lt_neg hra).trans_le hsb.1.1, hsb.1.2.trans_lt ha⟩
  exact (hstrip s hs b).2.2 hx

end Wormholes.Spatial.Germ
