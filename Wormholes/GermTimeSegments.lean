module

public import Wormholes.GermTimeCoordinates

/-!
# The time slices and closed segments in product coordinates
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.TimeCoordinates

open Filter
open scoped Topology

open CategoryTheory Set Cylinder SectionGerm
open scoped Manifold ContDiff

universe v u w b
variable {D : Type v} {Y : D → Type u} [∀ i, TopologicalSpace (Y i)]
  {admissibility : Rule Y} {sheaves : StructureSheaves.{v,u,w} Y} {pullbacks : Pullbacks admissibility sheaves}
    {i : D}
  {B : Type b} [TopologicalSpace B]
  (C : TimeCoordinates admissibility i B)

variable {s t : ℝ}

def slice (t : ℝ) : Set (Y i) := C.chart ⁻¹' sectionAt B t

def strip (s t : ℝ) : Set (Y i) := C.chart ⁻¹' segment B s t

theorem translation_slice (a : ℝ) : C.translation a '' C.slice 0 = C.slice a :=
  C.translation_image (by rw [timeTranslation_sectionAt, add_zero])

theorem translation_strip (a t : ℝ) : C.translation a '' C.strip 0 t = C.strip a (a+t) :=
  C.translation_image (by rw [timeTranslation_segment, add_zero])

theorem strip_union (hs : 0 < s) (ht : 0 < t) :
    C.strip 0 s ∪ C.strip s (s+t) = C.strip 0 (s+t) := by
  unfold strip
  rw [← preimage_union, segment_union B hs ht]

theorem strip_inter (hs : 0 < s) (ht : 0 < t) :
    C.strip 0 s ∩ C.strip s (s+t) = C.slice s := by
  unfold strip slice
  rw [← preimage_inter, segment_inter B hs ht]

theorem slice_left (h : s ≤ t) : C.slice s ⊆ C.strip s t := by
  intro x hx
  apply (mem_segment B s t (C.chart x)).mpr
  rw [(mem_sectionAt B s (C.chart x)).mp hx]
  exact ⟨le_rfl,h⟩

theorem slice_right (h : s ≤ t) : C.slice t ⊆ C.strip s t := by
  intro x hx
  apply (mem_segment B s t (C.chart x)).mpr
  rw [(mem_sectionAt B t (C.chart x)).mp hx]
  exact ⟨h,le_rfl⟩

theorem strip_left (hs : 0 < s) (ht : 0 < t) : C.strip 0 s ⊆ C.strip 0 (s+t) :=
  subset_union_left.trans (C.strip_union hs ht).subset

theorem strip_right (hs : 0 < s) (ht : 0 < t) : C.strip s (s+t) ⊆ C.strip 0 (s+t) :=
  subset_union_right.trans (C.strip_union hs ht).subset

variable [CompactSpace B]

theorem compact_slice (t : ℝ) : IsCompact (C.slice t) :=
  C.chart.isCompact_preimage.mpr (isCompact_sectionAt B t)

theorem compact_strip (s t : ℝ) : IsCompact (C.strip s t) :=
  C.chart.isCompact_preimage.mpr (isCompact_segment B s t)

end Wormholes.Spatial.Germ.TimeCoordinates
