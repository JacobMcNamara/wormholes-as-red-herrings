module

public import Wormholes.GermTimeSegments
public import Wormholes.GermCollarWidth

/-!
# Outward collars in product coordinates

The collar chart takes the closed negative strip to the band cut from
the region and its left slice to the gluing locus. Compactness of the spatial
factor supplies a uniform negative strip inside any open neighborhood
of the time-zero slice.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.TimeCoordinates

open Filter Set TopologicalSpace Cylinder
open scoped Topology

universe v u b
variable {D : Type v} {Y : D → Type u} [∀ i, TopologicalSpace (Y i)]
  {admissibility : Rule Y} {i j : D} {B : Type b} [TopologicalSpace B]
  (C : TimeCoordinates admissibility i B) (e : OpenPartialHomeomorph (ℝ × B) (Y j))

def collar : OpenPartialHomeomorph (Y i) (Y j) :=
  C.chart.toOpenPartialHomeomorph.trans e

theorem collar_apply (x : Y i) : C.collar e x = e (C.chart x) := rfl

theorem collar_image (S : Set (ℝ × B)) :
    C.collar e '' (C.chart ⁻¹' S) = e '' S := by
  change (e ∘ C.chart) '' (C.chart ⁻¹' S) = _
  rw [image_comp, C.chart.surjective.image_preimage]

theorem collar_strip (r : ℝ) :
    C.collar e '' C.strip (-r) 0 = collarBand e r :=
  C.collar_image e (segment B (-r) 0)

theorem collar_slice (r : ℝ) :
    C.collar e '' C.slice (-r) = collarCutSlice e r :=
  C.collar_image e (sectionAt B (-r))

theorem back_strip (r : ℝ) :
    C.translation (-r) '' C.strip 0 r = C.strip (-r) 0 := by
  rw [C.translation_strip, neg_add_cancel]

theorem exists_strip_subset [CompactSpace B] {U : Opens (Y i)} (hU : C.slice 0 ⊆ U) :
    ∃ d : ℝ, 0 < d ∧ ∀ r, 0 < r → r < d → C.strip (-r) 0 ⊆ U := by
  have h : ∀ b : B, ∀ᶠ z in 𝓝 ((0 : ℝ), b), C.chart.symm z ∈ U := by
    intro b
    refine C.chart.symm.continuous.continuousAt.preimage_mem_nhds
      (U.isOpen.mem_nhds (hU ?_))
    change C.chart (C.chart.symm (0, b)) ∈ sectionAt B 0
    rw [Homeomorph.apply_symm_apply, mem_sectionAt]
  obtain ⟨d, hd, hstrip⟩ := uniform_strip h
  refine ⟨d, hd, fun r _ hr x hx => ?_⟩
  have ht := (mem_segment B (-r) 0 (C.chart x)).mp hx
  have hem := hstrip (C.chart x).1 ⟨(neg_lt_neg hr).trans_le ht.1, ht.2.trans_lt hd⟩ (C.chart x).2
  change x ∈ U
  simpa only [Prod.mk.eta, Homeomorph.symm_apply_apply] using hem

end Wormholes.Spatial.Germ.TimeCoordinates
