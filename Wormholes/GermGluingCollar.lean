module

public import Wormholes.GermXStructureCollar
public import Wormholes.GermGluingComparison

/-!
# Gluing a collar back onto a region

The incoming boundary remains on the region after cutting
and the original outgoing boundary is the t = 0 end of the collar.
The two inclusions preserve the 𝓧-structures. If the components
of the cut determine maps from it, the pushout realizes the
original class with its prescribed boundary identifications.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.StructuredRegion.Cut

open CategoryTheory Set Outward Outward.ComponentMaps

universe v u w

variable {I : Type v} {X : I → Type u} [∀ i, TopologicalSpace (X i)]
  {admissibility : Rule X} {sheaves : StructureSheaves.{v,u,w} X} {action : Action admissibility sheaves}
    {i : I} {K L : Set (X i)}
  {B : Type*} [TopologicalSpace B] {e : OpenPartialHomeomorph (ℝ × B) (X i)}
  {hK : IsCompact K} {z : SectionGerm (sheaves i) K} {a r : ℝ} (c : Cut action hK z e a r)

/-- A compact part of the incoming boundary lying in the core. -/
def coreIncl (hL : IsCompact L) (hl : L ⊆ collarCut K e a r) :
    piece action hL (z.restrict (hl.trans c.core_sub)) ⟶ c.core :=
  incl hl (z.restrict_restrict c.core_sub hl)

theorem coreIncl_left (hL : IsCompact L) (hl : L ⊆ collarCut K e a r) :
    c.coreIncl hL hl ≫ c.left = incl (y := z) (hl.trans c.core_sub) rfl :=
  hom_ext (Region.incl_comp hl c.core_sub)

include c in
theorem zeroSlice_band : collarCutSlice e 0 ⊆ collarBand e r := by
  rintro _ ⟨⟨s,b⟩, hs, rfl⟩
  have h0 : s = -(0 : ℝ) := hs.1
  rw [neg_zero] at h0
  subst s
  exact ⟨(0,b), ⟨⟨(neg_neg_of_pos c.hr).le, le_rfl⟩, mem_univ b⟩, rfl⟩

include c in
theorem zeroSlice_sub : collarCutSlice e 0 ⊆ K := c.zeroSlice_band.trans c.band_sub

include c in
theorem compact_zeroSlice [CompactSpace B] : IsCompact (collarCutSlice e 0) := by
  have ha := c.hr.trans c.hra
  have h0 : {-(0 : ℝ)} ⊆ Ioo (-a) a := by
    rw [neg_zero]
    exact singleton_subset_iff.mpr ⟨neg_neg_of_pos ha, ha⟩
  exact (isCompact_singleton.prod isCompact_univ).image_of_continuousOn
    (e.continuousOn.mono ((prod_mono_left h0).trans c.source))

/-- The original terminal slice, still carrying the original germ. -/
def zeroSlice [CompactSpace B] : StructuredRegion action :=
  piece action c.compact_zeroSlice (z.restrict c.zeroSlice_sub)

def zeroSliceIncl [CompactSpace B] : c.zeroSlice ⟶ c.band :=
  incl c.zeroSlice_band (z.restrict_restrict c.band_sub c.zeroSlice_band)

theorem zeroSliceIncl_right [CompactSpace B] :
    c.zeroSliceIncl ≫ c.right = incl (y := z) c.zeroSlice_sub rfl :=
  hom_ext (Region.incl_comp c.zeroSlice_band c.band_sub)

universe j

variable [T2Space (X i)] {C D : Type*} [Groupoid C] [Groupoid D]
  {U : D ⥤ Boundary.{j} C} {Φ : C ⥤ StructuredRegion action}
  {hermitianData : Boundary.HermitianData C} {regionData : Realization U Φ} {forgetArrow :
    ForgetArrowOfTime hermitianData Φ}
  {A T V : Boundary.{j} C} {f : BordismIsoClass U hermitianData A T} {g : BordismIsoClass U hermitianData T V}
    {y : BordismIsoClass U hermitianData A V}

theorem isComposite (s : ComponentMaps Φ T c.cutSlice)
    (hs : ∀ {Z : StructuredRegion action} {m n : c.cutSlice ⟶ Z}, post Φ s m = post Φ s n → m = n)
    {p : ComponentMaps Φ A c.core} {q : ComponentMaps Φ V c.band}
    (hf : regionData.Represents forgetArrow f p (post Φ s c.first)) (hg : regionData.Represents forgetArrow g
      (post Φ s c.second) q)
    (hy : regionData.Represents forgetArrow y (post Φ p c.left) (post Φ q c.right)) :
      regionData.IsComposite forgetArrow g f y :=
  Realization.isComposite_of_pushout c.pushout s hs hf hg hy

theorem compose (h : regionData.ClosedUnderGluing forgetArrow) (s : ComponentMaps Φ T c.cutSlice)
    (hs : ∀ {Z : StructuredRegion action} {m n : c.cutSlice ⟶ Z}, post Φ s m = post Φ s n → m = n)
    {p : ComponentMaps Φ A c.core} {q : ComponentMaps Φ V c.band}
    (hf : regionData.Represents forgetArrow f p (post Φ s c.first)) (hg : regionData.Represents forgetArrow g
      (post Φ s c.second) q)
    (hy : regionData.Represents forgetArrow y (post Φ p c.left) (post Φ q c.right)) : h.compose g f = y :=
  h.compose_eq_iff.mpr (c.isComposite s hs hf hg hy)

theorem compose_at_cut [CompactSpace B] (h : regionData.ClosedUnderGluing forgetArrow)
    (hL : IsCompact L) (hl : L ⊆ collarCut K e a r)
    (s : ComponentMaps Φ T c.cutSlice)
    (hs : ∀ {Z : StructuredRegion action} {m n : c.cutSlice ⟶ Z}, post Φ s m = post Φ s n → m = n)
    {p : ComponentMaps Φ A (piece action hL (z.restrict (hl.trans c.core_sub)))}
    {q : ComponentMaps Φ V c.zeroSlice}
    (hf : regionData.Represents forgetArrow f (post Φ p (c.coreIncl hL hl)) (post Φ s c.first))
    (hg : regionData.Represents forgetArrow g (post Φ s c.second) (post Φ q c.zeroSliceIncl))
    (hy : regionData.Represents forgetArrow y
      (post Φ p (incl (ht := hK) (y := z) (hl.trans c.core_sub) rfl))
      (post Φ q (incl (ht := hK) (y := z) c.zeroSlice_sub rfl))) :
    h.compose g f = y := by
  apply c.compose h s hs hf hg
  rw [← post_comp, ← post_comp, coreIncl_left, zeroSliceIncl_right]
  exact hy

end Wormholes.Spatial.Germ.StructuredRegion.Cut
