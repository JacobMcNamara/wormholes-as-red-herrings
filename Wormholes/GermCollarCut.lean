module

public import Wormholes.GermCylinderRegion

/-!
# Cutting a positive band from an outward collar

The compact region occupies the nonpositive half of the collar chart.
Removing the open region above time -r leaves the slice at -r on
both pieces. The chart may have empty spatial factor.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ

open Set

variable {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]

def collarCut (K : Set X) (e : OpenPartialHomeomorph (ℝ × B) X) (a r : ℝ) : Set X :=
  K \ e '' (Ioo (-r) a ×ˢ univ)

def collarBand (e : OpenPartialHomeomorph (ℝ × B) X) (r : ℝ) : Set X :=
  e '' (Icc (-r) 0 ×ˢ univ)

/-- The slice at time −r where the collar is cut. -/
def collarCutSlice (e : OpenPartialHomeomorph (ℝ × B) X) (r : ℝ) : Set X :=
  e '' ({-r} ×ˢ univ)

variable {K : Set X} {e : OpenPartialHomeomorph (ℝ × B) X} {a r t : ℝ}

private theorem open_strip_subset (hra : r < a) : Ioo (-r) a ⊆ Ioo (-a) a :=
  fun _ h => ⟨(neg_lt_neg hra).trans h.1, h.2⟩

private theorem band_strip_subset (hr : 0 < r) (hra : r < a) : Icc (-r) 0 ⊆ Ioo (-a) a :=
  fun _ h => ⟨(neg_lt_neg hra).trans_le h.1, h.2.trans_lt (hr.trans hra)⟩

private theorem cutSlice_strip_subset (hr : 0 < r) (hra : r < a) : {-r} ⊆ Ioo (-a) a :=
  singleton_subset_iff.mpr (band_strip_subset hr hra ⟨le_rfl, (neg_neg_of_pos hr).le⟩)

theorem isCompact_collarCut (hK : IsCompact K)
    (hs : Ioo (-a) a ×ˢ univ ⊆ e.source) (hra : r < a) :
    IsCompact (collarCut K e a r) :=
  hK.diff (e.isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_univ)
    ((prod_mono_left (open_strip_subset hra)).trans hs))

theorem isCompact_collarBand [CompactSpace B] (hs : Ioo (-a) a ×ˢ univ ⊆ e.source)
    (hr : 0 < r) (hra : r < a) : IsCompact (collarBand e r) :=
  (isCompact_Icc.prod isCompact_univ).image_of_continuousOn
    (e.continuousOn.mono ((prod_mono_left (band_strip_subset hr hra)).trans hs))

theorem isCompact_collarCutSlice [CompactSpace B] (hs : Ioo (-a) a ×ˢ univ ⊆ e.source)
    (hr : 0 < r) (hra : r < a) : IsCompact (collarCutSlice e r) :=
  (isCompact_singleton.prod isCompact_univ).image_of_continuousOn
    (e.continuousOn.mono ((prod_mono_left (cutSlice_strip_subset hr hra)).trans hs))

private theorem mem_collar_image (hs : Ioo (-a) a ×ˢ univ ⊆ e.source)
    {I : Set ℝ} (hI : I ⊆ Ioo (-a) a) (ht : t ∈ Ioo (-a) a) (b : B) :
    e (t,b) ∈ e '' (I ×ˢ univ) ↔ t ∈ I := by
  constructor
  · rintro ⟨z, hz, he⟩
    have h : z = (t,b) := e.injOn (hs ⟨hI hz.1, hz.2⟩) (hs ⟨ht, mem_univ _⟩) he
    subst z
    exact hz.1
  · exact fun h => ⟨(t,b), ⟨h, mem_univ _⟩, rfl⟩

theorem mem_collarBand_iff (hs : Ioo (-a) a ×ˢ univ ⊆ e.source)
    (hr : 0 < r) (hra : r < a) (ht : t ∈ Ioo (-a) a) (b : B) :
    e (t,b) ∈ collarBand e r ↔ t ∈ Icc (-r) 0 :=
  mem_collar_image hs (band_strip_subset hr hra) ht b

theorem mem_collarCutSlice_iff (hs : Ioo (-a) a ×ˢ univ ⊆ e.source)
    (hr : 0 < r) (hra : r < a) (ht : t ∈ Ioo (-a) a) (b : B) :
    e (t,b) ∈ collarCutSlice e r ↔ t = -r :=
  mem_collar_image hs (cutSlice_strip_subset hr hra) ht b

variable (hk : ∀ s ∈ Ioo (-a) a, ∀ b : B, e (s,b) ∈ K ↔ s ≤ 0)

include hk

theorem mem_collarCut_iff (hs : Ioo (-a) a ×ˢ univ ⊆ e.source)
    (hr : 0 < r) (hra : r < a) (ht : t ∈ Ioo (-a) a) (b : B) :
    e (t,b) ∈ collarCut K e a r ↔ t ≤ -r := by
  rw [collarCut, mem_sdiff, hk t ht b, mem_collar_image hs (open_strip_subset hra) ht b]
  simp only [mem_Ioo, ht.2, and_true, not_lt]
  exact ⟨And.right, fun h => ⟨h.trans (neg_neg_of_pos hr).le, h⟩⟩

theorem collarCut_union_band (hr : 0 < r) (hra : r < a) :
    collarCut K e a r ∪ collarBand e r = K := by
  apply Subset.antisymm
  · rintro x (hx | ⟨⟨s,b⟩, hs, rfl⟩)
    · exact hx.1
    · exact (hk s (band_strip_subset hr hra hs.1) b).mpr hs.1.2
  · intro x hx
    by_cases h : x ∈ e '' (Ioo (-r) a ×ˢ univ)
    · obtain ⟨⟨s,b⟩, hs, rfl⟩ := h
      have ht := (hk s (open_strip_subset hra hs.1) b).mp hx
      exact Or.inr ⟨(s,b), ⟨⟨hs.1.1.le, ht⟩, mem_univ _⟩, rfl⟩
    · exact Or.inl ⟨hx, h⟩

theorem collarCut_inter_band (hs : Ioo (-a) a ×ˢ univ ⊆ e.source)
    (hr : 0 < r) (hra : r < a) :
    collarCut K e a r ∩ collarBand e r = collarCutSlice e r := by
  apply Subset.antisymm
  · rintro x ⟨hx, ⟨⟨s,b⟩, hsb, rfl⟩⟩
    have ht : s ∈ Ioo (-a) a := band_strip_subset hr hra hsb.1
    exact (mem_collarCutSlice_iff hs hr hra ht b).mpr
      (le_antisymm ((mem_collarCut_iff hk hs hr hra ht b).mp hx) hsb.1.1)
  · rintro x ⟨⟨s,b⟩, hsb, rfl⟩
    have he : s = -r := hsb.1
    subst s
    have ht : -r ∈ Ioo (-a) a := cutSlice_strip_subset hr hra hsb.1
    exact ⟨(mem_collarCut_iff hk hs hr hra ht b).mpr le_rfl,
      (mem_collarBand_iff hs hr hra ht b).mpr ⟨le_rfl, (neg_neg_of_pos hr).le⟩⟩

theorem subset_collarCut_of_disjoint (hr : 0 < r) (hra : r < a)
    {S : Set X} (hS : S ⊆ K) (hd : Disjoint S (collarBand e r)) :
    S ⊆ collarCut K e a r := by
  intro x hx
  have hu := hS hx
  rw [← collarCut_union_band hk hr hra] at hu
  exact hu.resolve_right (disjoint_left.mp hd hx)

end Wormholes.Spatial.Germ
