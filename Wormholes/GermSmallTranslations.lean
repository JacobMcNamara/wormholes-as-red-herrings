module

public import Wormholes.GermLocalTimeTranslations
public import Wormholes.GermTimeSegments
public import Wormholes.GermCollarWidth
public import Wormholes.GermSectionCover

/-!
# Small translations on a neighborhood of time zero

Inside an open strip of width at most the given translation bound, any
translation from a nonempty open subset back into the strip is small.
On the empty open set uniqueness of sections follows from the sheaf law.
-/

@[expose] public noncomputable section

namespace Wormholes.Spatial.Germ.TimeCoordinates

open TopologicalSpace Filter Set Cylinder SectionGerm
open scoped Topology

universe v u w b
variable {D : Type v} {Y : D → Type u} [∀ i, TopologicalSpace (Y i)]
  {admissibility : Rule Y} {sheaves : StructureSheaves.{v,u,w} Y} {i : D}
  {B : Type b} [TopologicalSpace B] (pullbacks : Pullbacks admissibility sheaves)
    (C : TimeCoordinates admissibility i B)
  {U : Opens (Y i)}

def SmallTranslations (x : Sections (sheaves i) U) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ {W : Opens (Y i)} (h : W ≤ U) (a : ℝ) (_ : |a| < δ)
    (ha : MapsTo (C.translation a) W U), pullbacks.pull (C.translationPatch a ha) x = res (sheaves i) h x

theorem exists_time_window [CompactSpace B] (hU : C.slice 0 ⊆ U) (d : ℝ) (hd : 0 < d) :
    ∃ V : Opens (Y i), C.slice 0 ⊆ V ∧ V ≤ U ∧ ∀ y ∈ V, |(C.chart y).1| < d := by
  have h : ∀ b : B, ∀ᶠ z in 𝓝 ((0:ℝ),b), C.chart.symm z ∈ U := by
    intro b
    have h0 : C.chart.symm (0,b) ∈ U := by
      apply hU
      rw [slice, mem_preimage, Homeomorph.apply_symm_apply]
      exact (mem_sectionAt B 0 (0,b)).mpr rfl
    exact C.chart.symm.continuous.continuousAt.preimage_mem_nhds (U.isOpen.mem_nhds h0)
  obtain ⟨a, ha, hwin⟩ := uniform_strip h
  let ε := min a d
  let V : Opens (Y i) := ⟨{y | |(C.chart y).1| < ε},
    isOpen_lt (continuous_fst.comp C.chart.continuous).abs continuous_const⟩
  refine ⟨V, ?_, ?_, ?_⟩
  · intro y hy
    change |(C.chart y).1| < ε
    rw [(mem_sectionAt B 0 (C.chart y)).mp hy, abs_zero]
    exact lt_min ha hd
  · intro y hy
    have h' : |(C.chart y).1| < ε := hy
    have hm := hwin (C.chart y).1 (abs_lt.mp (h'.trans_le (min_le_left _ _))) (C.chart y).2
    change C.chart.symm (C.chart y) ∈ U at hm
    rwa [Homeomorph.symm_apply_apply] at hm
  · intro y hy
    exact (show |(C.chart y).1| < ε from hy).trans_le (min_le_right _ _)

theorem shrink_translations [CompactSpace B] (hU : C.slice 0 ⊆ U)
    (x : Sections (sheaves i) U) (h : SmallTranslations pullbacks C x) :
    ∃ V : Opens (Y i), C.slice 0 ⊆ V ∧ ∃ k : V ≤ U, InvariantOn pullbacks C (res (sheaves i) k x) := by
  obtain ⟨δ, hδ, hsmall⟩ := h
  obtain ⟨V, hV, k, hbound⟩ := C.exists_time_window hU (δ / 2) (half_pos hδ)
  refine ⟨V, hV, k, ?_⟩
  intro W hw a ha
  by_cases hn : (W : Set (Y i)).Nonempty
  · obtain ⟨y, hy⟩ := hn
    have hj := hbound y (hw hy)
    have hk := hbound (C.translation a y) (ha hy)
    rw [C.chart_translation] at hk
    change |a + (C.chart y).1| < δ / 2 at hk
    have hd : |a| < δ := by
      calc
        |a| = |(a + (C.chart y).1) - (C.chart y).1| := by rw [add_sub_cancel_right]
        _ ≤ |a + (C.chart y).1| + |(C.chart y).1| := abs_sub _ _
        _ < δ / 2 + δ / 2 := add_lt_add hk hj
        _ = δ := add_halves _
    rw [← pullbacks.enlarge, res_res]
    exact hsmall (hw.trans k) a hd (fun _ hx => k (ha hx))
  · exact eq_on_cover (sheaves i) (fun _ : Empty => W) W (fun _ => le_rfl)
      (fun y hy => (hn ⟨y, hy⟩).elim) (fun j => j.elim)

end Wormholes.Spatial.Germ.TimeCoordinates
