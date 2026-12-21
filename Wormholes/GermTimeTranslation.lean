module

public import Wormholes.GermCylinderEnd
public import Wormholes.GermCylinderRegion
public import Wormholes.GermReflectionSmooth

/-!
# Smooth translation and adjacent finite cylinders

Adjacent closed time intervals cover the full cylinder and meet in
the common time slice. Translation identifies the second cylinder with
one starting at zero and is smooth in both directions on ambient charts.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.Cylinder

open Set Filter
open scoped Manifold ContDiff Topology

section Sets

variable (B : Type*)

/-- The closed portion of a cylinder between two specified times. -/
def segment (s t : ℝ) : Set (ℝ × B) := Icc s t ×ˢ univ

/-- A single time slice of a cylinder. -/
def sectionAt (s : ℝ) : Set (ℝ × B) := {s} ×ˢ univ

theorem segment_zero (t : ℝ) : segment B 0 t = region t B :=
  (region_eq_prod t B).symm

theorem sectionAt_eq_level (s : ℝ) : sectionAt B s = level s B := by
  ext x
  simp [sectionAt, level]

theorem mem_segment (s t : ℝ) (x : ℝ × B) :
    x ∈ segment B s t ↔ s ≤ x.1 ∧ x.1 ≤ t := by
  simp [segment]

theorem mem_sectionAt (s : ℝ) (x : ℝ × B) : x ∈ sectionAt B s ↔ x.1 = s := by
  simp [sectionAt]

theorem segment_inter {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    segment B 0 s ∩ segment B s (s + t) = sectionAt B s := by
  rw [segment, segment, ← inter_prod, Icc_inter_Icc_eq_singleton hs.le (le_add_of_nonneg_right ht.le)]
  rfl

theorem segment_union {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    segment B 0 s ∪ segment B s (s + t) = segment B 0 (s + t) := by
  rw [segment, segment, ← union_prod, Icc_union_Icc_eq_Icc hs.le (le_add_of_nonneg_right ht.le)]
  rfl

/-- Translation of the time coordinate leaves the spatial coordinate fixed. -/
def timeTranslation (a : ℝ) (x : ℝ × B) : ℝ × B := (a + x.1, x.2)

theorem timeTranslation_left_inv (a : ℝ) :
    Function.LeftInverse (timeTranslation B (-a)) (timeTranslation B a) := by
  intro x
  simp [timeTranslation]

theorem timeTranslation_right_inv (a : ℝ) :
    Function.RightInverse (timeTranslation B (-a)) (timeTranslation B a) := by
  intro x
  simp [timeTranslation]

theorem timeTranslation_mem_segment (a s t : ℝ) (x : ℝ × B) :
    timeTranslation B a x ∈ segment B (a + s) (a + t) ↔ x ∈ segment B s t := by
  simp [mem_segment, timeTranslation]

theorem timeTranslation_mem_sectionAt (a s : ℝ) (x : ℝ × B) :
    timeTranslation B a x ∈ sectionAt B (a + s) ↔ x ∈ sectionAt B s := by
  simp [mem_sectionAt, timeTranslation]

theorem timeTranslation_segment (a s t : ℝ) :
    timeTranslation B a '' segment B s t = segment B (a + s) (a + t) := by
  refine Subset.antisymm (image_subset_iff.mpr fun x hx =>
    (timeTranslation_mem_segment B a s t x).mpr hx) ?_
  intro y hy
  refine ⟨timeTranslation B (-a) y, (timeTranslation_mem_segment B a s t _).mp ?_,
    timeTranslation_right_inv B a y⟩
  rwa [timeTranslation_right_inv B a y]

theorem timeTranslation_sectionAt (a s : ℝ) :
    timeTranslation B a '' sectionAt B s = sectionAt B (a + s) := by
  refine Subset.antisymm (image_subset_iff.mpr fun x hx =>
    (timeTranslation_mem_sectionAt B a s x).mpr hx) ?_
  intro y hy
  refine ⟨timeTranslation B (-a) y, (timeTranslation_mem_sectionAt B a s _).mp ?_,
    timeTranslation_right_inv B a y⟩
  rwa [timeTranslation_right_inv B a y]

variable [TopologicalSpace B]

theorem isClosed_segment (s t : ℝ) : IsClosed (segment B s t) :=
  isClosed_Icc.prod isClosed_univ

theorem isClosed_sectionAt (s : ℝ) : IsClosed (sectionAt B s) :=
  isClosed_singleton.prod isClosed_univ

theorem isCompact_segment [CompactSpace B] (s t : ℝ) : IsCompact (segment B s t) :=
  isCompact_Icc.prod isCompact_univ

theorem isCompact_sectionAt [CompactSpace B] (s : ℝ) : IsCompact (sectionAt B s) :=
  isCompact_singleton.prod isCompact_univ

theorem timeTranslation_left_nhds (a : ℝ) (x : ℝ × B) :
    timeTranslation B (-a) ∘ timeTranslation B a =ᶠ[𝓝 x] id :=
  Eventually.of_forall (timeTranslation_left_inv B a)

theorem timeTranslation_right_nhds (a : ℝ) (x : ℝ × B) :
    timeTranslation B a ∘ timeTranslation B (-a) =ᶠ[𝓝 x] id :=
  Eventually.of_forall (timeTranslation_right_inv B a)

theorem timeTranslation_eq_translationProdHomeomorph (a : ℝ) :
    timeTranslation B a = ⇑(translationProdHomeomorph 0 a (Homeomorph.refl B)) := by
  funext x
  exact Prod.ext (show a + x.1 = a + (x.1 - 0) by rw [sub_zero]) rfl

end Sets

section Smooth

variable {VectorSpace : Type*} [NormedAddCommGroup VectorSpace] [NormedSpace ℝ VectorSpace]
  {ModelSpace : Type*} [TopologicalSpace ModelSpace] (smoothModel : ModelWithCorners ℝ VectorSpace ModelSpace)
  (B : Type*) [TopologicalSpace B] [ChartedSpace ModelSpace B]

local notation "productModel" => ModelWithCorners.prod (𝓘(ℝ, ℝ)) smoothModel

theorem timeTranslation_contMDiff (a : ℝ) : ContMDiff productModel productModel ∞ (timeTranslation B a) := by
  have h : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ => a + t) :=
    (contDiff_const.add contDiff_id).contMDiff
  exact (h.comp contMDiff_fst).prodMk contMDiff_snd

theorem timeTranslation_contMDiffAt (a : ℝ) (x : ℝ × B) :
    ContMDiffAt productModel productModel ∞ (timeTranslation B a) x :=
  (timeTranslation_contMDiff smoothModel B a).contMDiffAt

end Smooth

end Wormholes.Spatial.Germ.Cylinder
